macro_rules! g4 {
    ($v:ident, $a:literal, $b:literal, $c:literal, $d:literal, $x:expr, $y:expr) => {
        $v[$a] = add(add($v[$a], $x), $v[$b]);
        $v[$d] = rot16(xor($v[$d], $v[$a]));
        $v[$c] = add($v[$c], $v[$d]);
        $v[$b] = rot12(xor($v[$b], $v[$c]));
        $v[$a] = add(add($v[$a], $y), $v[$b]);
        $v[$d] = rot8(xor($v[$d], $v[$a]));
        $v[$c] = add($v[$c], $v[$d]);
        $v[$b] = rot7(xor($v[$b], $v[$c]));
    };
}

macro_rules! round4 {
    ($v:ident, $m:ident, $s:expr) => {
        g4!($v, 0, 4, 8, 12, $m[$s[0]], $m[$s[1]]);
        g4!($v, 1, 5, 9, 13, $m[$s[2]], $m[$s[3]]);
        g4!($v, 2, 6, 10, 14, $m[$s[4]], $m[$s[5]]);
        g4!($v, 3, 7, 11, 15, $m[$s[6]], $m[$s[7]]);
        g4!($v, 0, 5, 10, 15, $m[$s[8]], $m[$s[9]]);
        g4!($v, 1, 6, 11, 12, $m[$s[10]], $m[$s[11]]);
        g4!($v, 2, 7, 8, 13, $m[$s[12]], $m[$s[13]]);
        g4!($v, 3, 4, 9, 14, $m[$s[14]], $m[$s[15]]);
    };
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
macro_rules! round8 {
    ($v:ident, $m:ident, $w:ident, $n:ident, $s:expr) => {
        g4!($v, 0, 4, 8, 12, $m[$s[0]], $m[$s[1]]);
        g4!($w, 0, 4, 8, 12, $n[$s[0]], $n[$s[1]]);
        g4!($v, 1, 5, 9, 13, $m[$s[2]], $m[$s[3]]);
        g4!($w, 1, 5, 9, 13, $n[$s[2]], $n[$s[3]]);
        g4!($v, 2, 6, 10, 14, $m[$s[4]], $m[$s[5]]);
        g4!($w, 2, 6, 10, 14, $n[$s[4]], $n[$s[5]]);
        g4!($v, 3, 7, 11, 15, $m[$s[6]], $m[$s[7]]);
        g4!($w, 3, 7, 11, 15, $n[$s[6]], $n[$s[7]]);
        g4!($v, 0, 5, 10, 15, $m[$s[8]], $m[$s[9]]);
        g4!($w, 0, 5, 10, 15, $n[$s[8]], $n[$s[9]]);
        g4!($v, 1, 6, 11, 12, $m[$s[10]], $m[$s[11]]);
        g4!($w, 1, 6, 11, 12, $n[$s[10]], $n[$s[11]]);
        g4!($v, 2, 7, 8, 13, $m[$s[12]], $m[$s[13]]);
        g4!($w, 2, 7, 8, 13, $n[$s[12]], $n[$s[13]]);
        g4!($v, 3, 4, 9, 14, $m[$s[14]], $m[$s[15]]);
        g4!($w, 3, 4, 9, 14, $n[$s[14]], $n[$s[15]]);
    };
}

macro_rules! rounds4 {
    ($v:ident, $m:ident) => {
        round4!($v, $m, SCHEDULE[0]);
        round4!($v, $m, SCHEDULE[1]);
        round4!($v, $m, SCHEDULE[2]);
        round4!($v, $m, SCHEDULE[3]);
        round4!($v, $m, SCHEDULE[4]);
        round4!($v, $m, SCHEDULE[5]);
        round4!($v, $m, SCHEDULE[6]);
    };
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
macro_rules! rounds8 {
    ($v:ident, $m:ident, $w:ident, $n:ident) => {
        round8!($v, $m, $w, $n, SCHEDULE[0]);
        round8!($v, $m, $w, $n, SCHEDULE[1]);
        round8!($v, $m, $w, $n, SCHEDULE[2]);
        round8!($v, $m, $w, $n, SCHEDULE[3]);
        round8!($v, $m, $w, $n, SCHEDULE[4]);
        round8!($v, $m, $w, $n, SCHEDULE[5]);
        round8!($v, $m, $w, $n, SCHEDULE[6]);
    };
}

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
pub(crate) mod neon;

#[cfg(target_arch = "x86_64")]
mod sse41;
#[cfg(target_arch = "x86_64")]
pub(crate) mod x86;
