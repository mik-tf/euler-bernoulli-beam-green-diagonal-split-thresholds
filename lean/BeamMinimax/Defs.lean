import Mathlib

namespace BeamMinimax
noncomputable section

def H_cl (u v : ℝ) : ℝ :=
  (1 + u) ^ 2 * (1 - v) ^ 2 * (1 + 2 * v - 2 * u - u * v)

def H_hi (u v : ℝ) : ℝ :=
  (1 + u) * (1 - v) * (1 + v - u - (u ^ 2 + v ^ 2) / 2)

def h_cl (y : ℝ) : ℝ := H_cl 0 y

def h_hi (y : ℝ) : ℝ := H_hi 0 y

def c_cl (r : ℝ) : ℝ :=
  -(r + 1) ^ 2 / (2 * (r - 1) * (2 * r + 1))

def c_hi (r : ℝ) : ℝ :=
  8 * (r + 1) / (3 * (r - 2) * (r ^ 2 - 2 * r - 2))

def D_cl (r c : ℝ) : ℝ := H_cl r r - c * (h_cl r) ^ 2

def D_hi (r c : ℝ) : ℝ := H_hi r r - c * (h_hi r) ^ 2

def dD_cl_dr (r c : ℝ) : ℝ :=
  -6 * r * (r - 1) ^ 2 * (4 * c * r ^ 2 - 2 * c * r - 2 * c + r ^ 2 + 2 * r + 1)

def dD_hi_dr (r c : ℝ) : ℝ :=
  -r * (r - 1) * (3 * c * r ^ 3 - 12 * c * r ^ 2 + 6 * c * r + 12 * c - 8 * r - 8) / 2

def K_cl_in (r y : ℝ) : ℝ := H_cl y r - c_cl r * h_cl r * h_cl y

def K_cl_out (r y : ℝ) : ℝ := H_cl r y - c_cl r * h_cl r * h_cl y

def K_cl_neg (r y : ℝ) : ℝ := H_cl (-r) y - c_cl r * h_cl r * h_cl y

def F_cl_in (r y : ℝ) : ℝ := ((K_cl_in r y) ^ 2 + (K_cl_neg r y) ^ 2) / 2

def F_cl_out (r y : ℝ) : ℝ := ((K_cl_out r y) ^ 2 + (K_cl_neg r y) ^ 2) / 2

def K_hi_in (r y : ℝ) : ℝ := H_hi y r - c_hi r * h_hi r * h_hi y

def K_hi_out (r y : ℝ) : ℝ := H_hi r y - c_hi r * h_hi r * h_hi y

def K_hi_neg (r y : ℝ) : ℝ := H_hi (-r) y - c_hi r * h_hi r * h_hi y

def F_hi_in (r y : ℝ) : ℝ := ((K_hi_in r y) ^ 2 + (K_hi_neg r y) ^ 2) / 2

def F_hi_out (r y : ℝ) : ℝ := ((K_hi_out r y) ^ 2 + (K_hi_neg r y) ^ 2) / 2

def P_cl (r : ℝ) : ℝ :=
  r ^ 4 - 32 * r ^ 3 + 12 * r ^ 2 + 4 * r - 1

def P_hi (r : ℝ) : ℝ :=
  3 * r ^ 6 - 24 * r ^ 5 + 114 * r ^ 4 - 276 * r ^ 3 + 68 * r ^ 2 + 64 * r - 16

def J_cl (r y : ℝ) : ℝ :=
  -(r - 1) ^ 2 * (8 * r ^ 4 * y ^ 3 - 12 * r ^ 4 * y ^ 2 - 15 * r ^ 4 * y + 20 * r ^ 4 +
    24 * r ^ 3 * y ^ 3 - 72 * r ^ 3 * y ^ 2 + 72 * r ^ 3 * y + 40 * r ^ 3 +
    12 * r ^ 2 * y ^ 3 - 96 * r ^ 2 * y ^ 2 + 198 * r ^ 2 * y + 16 * r ^ 2 -
    24 * r * y ^ 2 - 120 * r * y - 8 * r + 20 * y ^ 3 + 12 * y ^ 2 + 9 * y - 4) / 4

def J_hi (r y : ℝ) : ℝ :=
  -(r - 1) ^ 2 * (18 * r ^ 4 * y - 24 * r ^ 4 - 108 * r ^ 3 * y + 72 * r ^ 3 +
    25 * r ^ 2 * y ^ 3 - 168 * r ^ 2 * y ^ 2 + 657 * r ^ 2 * y + 112 * r ^ 2 -
    4 * r * y ^ 3 - 120 * r * y ^ 2 - 396 * r * y - 16 * r +
    52 * y ^ 3 + 48 * y ^ 2 + 36 * y - 32) / (36 * (r - 2) ^ 2)

end

end BeamMinimax
