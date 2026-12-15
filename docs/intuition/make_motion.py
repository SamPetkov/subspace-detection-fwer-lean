"""Run python make_motion.py with Pillow installed to render motion.gif beside it.

Animate a deterministic perturbation of the d=2 bridge in Theorem 1.3(d).
"""
from functools import lru_cache
from math import cos, pi
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

WIDTH, HEIGHT, SCALE = 840, 420, 2
NAVY, TEXT, MUTED, GRID = "#0B192B", "#FFF4DB", "#B1C6D9", "#2B435B"
TEAL, GOLD, CORAL = "#49DBCA", "#FFCA62", "#FF856E"


@lru_cache(None)
def font(size, style):
    faces = {"normal": ("segoeui.ttf", "DejaVuSans.ttf"),
             "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
             "mono": ("consola.ttf", "DejaVuSansMono.ttf")}
    for name in faces[style]:
        try:
            return ImageFont.truetype(name, size * SCALE)
        except OSError:
            pass
    return ImageFont.load_default(size=size * SCALE)


def xy(x, y):
    return round(x * SCALE), round(y * SCALE)


def label(x, y, string, size=18, color=TEXT, style="normal", anchor="mm"):
    draw.text(xy(x, y), string, fill=color, font=font(size, style), anchor=anchor)


def line(points, color=GRID, width=1):
    draw.line([xy(x, y) for x, y in points], fill=color, width=round(width * SCALE),
              joint="curve")


def dot(x, y, radius, color):
    draw.ellipse([xy(x - radius, y - radius), xy(x + radius, y + radius)], fill=color)


def box(x1, y1, x2, y2, color, radius=4):
    draw.rounded_rectangle([xy(x1, y1), xy(x2, y2)], radius * SCALE, fill=color)



def greedy(values):
    scores = [(a + b) ** 2 / 2 for a, b in zip(values, values[1:])]
    remaining = set(range(len(scores)))
    selected = []
    while remaining:
        winner = min(remaining, key=lambda i: (-scores[i], i))
        selected.append(winner)
        remaining = {i for i in remaining if abs(i - winner) >= 2}
    return scores, selected


def frame(phase):
    global draw
    canvas = Image.new("RGB", (WIDTH * SCALE, HEIGHT * SCALE), NAVY)
    draw = ImageDraw.Draw(canvas)
    # Opposite perturbations preserve both true scores exactly.
    a = round(0.28 * cos(2 * pi * phase), 6)
    values = (1 - a, 1 + a, 1 + a, 1 - a)
    scores, selected = greedy(values)
    assert scores[0] == scores[2] == 2
    assert selected == ([1] if a > 0 else [0, 2])

    label(31, 36, "Two pulses, three possible starts", 25, TEXT, "bold", "lm")
    label(806, 37, "Score = (pair sum)² / 2", 19, MUTED, "normal", "rm")
    line([(32, 63), (807, 63)])
    xs = [133, 325, 517, 709]
    for j in (0, 2):
        center = (xs[j] + xs[j + 1]) / 2
        label(center, 86, f"Pulse {1 + j // 2}", 18, TEAL, "bold")
        line([(center - 163, 110), (center - 163, 102),
              (center + 163, 102), (center + 163, 110)], TEAL, 1.5)

    # Readings as four lollipops with one common reference level.
    base = 214
    line([(67, base), (773, base)])
    for x in range(65, 777, 10):
        if all(abs(x + 2.5 - sx) > 25 for sx in xs):
            line([(x, base - 57), (x + 5, base - 57)], GRID, 1.5)
    label(46, base - 57, "1", 16, MUTED, "mono")
    for x, v in zip(xs, values):
        y = base - 57 * v
        line([(x, base), (x, y)], "#397B85", 6)
        dot(x, y, 7, TEAL)
        label(x, y - 20, f"{v:.2f}", 19, TEXT, "mono")

    # Each candidate combines exactly two readings, including the bridge.
    for i, score in enumerate(scores):
        x1, x2 = xs[i], xs[i + 1]
        mid = (x1 + x2) / 2
        color = GOLD if i == 1 else TEAL
        kept = i in selected
        shade = color if kept else "#577189"
        line([(x1 + 6, 223), (mid, 251), (x2 - 6, 223)], shade, 2)
        dot(mid, 251, 4, shade)
        label(mid, 272, f"Start {i+1}" if i != 1 else "Start 2  ·  bridge",
              17, color, "bold")
        box(mid - 82, 291, mid + 82, 302, GRID)
        box(mid - 82, 291, mid - 82 + 164 * score / 3.4, 302, color)
        label(mid, 324, f"{score:.2f}", 23, TEXT, "mono")
        if kept:
            box(mid - 68, 353, mid + 68, 391, color, 19)
            label(mid, 371, "Kept", 18, NAVY, "bold")
        else:
            line([(mid - 46, 366), (mid - 35, 377)], CORAL, 2)
            line([(mid - 46, 377), (mid - 35, 366)], CORAL, 2)
            label(mid + 9, 371, "Erased", 17, CORAL, "bold")
    label(32, 321, "Score", 17, MUTED, "normal", "lm")
    label(32, 371, "Greedy pick", 17, MUTED, "normal", "lm")

    return canvas.resize((WIDTH, HEIGHT), Image.Resampling.LANCZOS)


def main():
    # A shared palette keeps lettering stable across the entire loop.
    samples = [frame(i / 8) for i in range(5)]
    strip = Image.new("RGB", (WIDTH, HEIGHT * len(samples)))
    for i, sample in enumerate(samples):
        strip.paste(sample, (0, i * HEIGHT))
    palette = strip.quantize(colors=192)
    count = 84
    frames = [frame(i / count).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(count)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=80, loop=0, disposal=1)


if __name__ == "__main__":
    main()
