import BeamMinimax.Stationary
import BeamMinimax.Certificates

namespace BeamMinimax

private lemma mobius_r_eq' (R r u : ℝ) (hden : R - r ≠ 0) (hu1 : 1 + u ≠ 0)
    (hu : u = r / (R - r)) : r = R * u / (1 + u) := by
  have hu_mul : u * (R - r) = r := by rw [hu, div_mul_cancel₀ _ hden]
  rw [eq_div_iff hu1]
  apply mul_right_cancel₀ hden
  calc r * (1 + u) * (R - r)
      = r * (R - r) + r * (u * (R - r)) := by ring
    _ = r * (R - r) + r * r := by rw [hu_mul]
    _ = R * (u * (R - r)) := by rw [hu_mul]; ring
    _ = R * u * (R - r) := by ring

private lemma mobius_y_out_eq' (r y z : ℝ) (hden : 1 - y ≠ 0) (hz1 : 1 + z ≠ 0)
    (hz : z = (y - r) / (1 - y)) : y = (r + z) / (1 + z) := by
  have hz_mul : z * (1 - y) = y - r := by rw [hz, div_mul_cancel₀ _ hden]
  rw [eq_div_iff hz1]
  apply mul_right_cancel₀ hden
  calc y * (1 + z) * (1 - y)
      = y * (1 - y) + y * (z * (1 - y)) := by ring
    _ = y * (1 - y) + y * (y - r) := by rw [hz_mul]
    _ = r * (1 - y) + (y - r) := by ring
    _ = (r + z) * (1 - y) := by rw [← hz_mul]; ring

private lemma cert_J_hi_nonneg (z u : ℝ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    0 ≤ cert_J_hi z u := by
  unfold cert_J_hi
  refine div_nonneg ?_ (by norm_num)
  unfold cert_J_hi_int
  positivity

private lemma cert_B_hi_nonneg (z u : ℝ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    0 ≤ cert_B_hi z u := by
  unfold cert_B_hi
  refine div_nonneg ?_ (by norm_num)
  unfold cert_B_hi_int
  positivity

set_option maxHeartbeats 1600000 in
private lemma cert_J_hi_identity (z u : ℝ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    let r := ((61 : ℝ) / 250) * u / (1 + u)
    let y := r * z / (1 + z)
    J_hi r y * (36 * (r - 2) ^ 2 * (1 + z) ^ 3 * (1 + u) ^ 7) = cert_J_hi z u := by
  intro r y
  have hz1 : 1 + z ≠ 0 := by linarith
  have hu1 : 1 + u ≠ 0 := by linarith
  have hr2 : r - 2 ≠ 0 := by
    dsimp [r]
    have hlt : ((61 : ℝ) / 250) * u / (1 + u) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hr2sq : 36 * (r - 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hr2)
  have hy_mul : y * (1 + z) = r * z := div_mul_cancel₀ _ hz1
  have hr_mul : 250 * (r * (1 + u)) = 61 * u := by rw [div_mul_cancel₀ _ hu1]; ring
  unfold cert_J_hi
  apply mul_right_cancel₀ (by norm_num : (61035156250000000 : ℝ) ≠ 0)
  rw [div_mul_cancel₀ _ (by norm_num)]
  have hJ_clear : J_hi r y * (36 * (r - 2) ^ 2 * (1 + z) ^ 3 * (1 + u) ^ 7) =
      (J_hi r y * (36 * (r - 2) ^ 2)) * (1 + z) ^ 3 * (1 + u) ^ 7 := by ring
  rw [hJ_clear]
  have hJ_poly : J_hi r y * (36 * (r - 2) ^ 2) =
      -(r - 1) ^ 2 * (18 * r ^ 4 * y - 24 * r ^ 4 - 108 * r ^ 3 * y + 72 * r ^ 3 +
        25 * r ^ 2 * y ^ 3 - 168 * r ^ 2 * y ^ 2 + 657 * r ^ 2 * y + 112 * r ^ 2 -
        4 * r * y ^ 3 - 120 * r * y ^ 2 - 396 * r * y - 16 * r +
        52 * y ^ 3 + 48 * y ^ 2 + 36 * y - 32) := by
    unfold J_hi; rw [div_mul_cancel₀ _ hr2sq]
  rw [hJ_poly]
  have hz_clear :
      -(r - 1) ^ 2 * (18 * r ^ 4 * y - 24 * r ^ 4 - 108 * r ^ 3 * y + 72 * r ^ 3 +
        25 * r ^ 2 * y ^ 3 - 168 * r ^ 2 * y ^ 2 + 657 * r ^ 2 * y + 112 * r ^ 2 -
        4 * r * y ^ 3 - 120 * r * y ^ 2 - 396 * r * y - 16 * r +
        52 * y ^ 3 + 48 * y ^ 2 + 36 * y - 32) * (1 + z) ^ 3 =
      -(r - 1) ^ 2 * (18 * r ^ 4 * (r * z) * (1 + z) ^ 2 - 24 * r ^ 4 * (1 + z) ^ 3 -
        108 * r ^ 3 * (r * z) * (1 + z) ^ 2 + 72 * r ^ 3 * (1 + z) ^ 3 +
        25 * r ^ 2 * (r * z) ^ 3 - 168 * r ^ 2 * (r * z) ^ 2 * (1 + z) +
        657 * r ^ 2 * (r * z) * (1 + z) ^ 2 + 112 * r ^ 2 * (1 + z) ^ 3 -
        4 * r * (r * z) ^ 3 - 120 * r * (r * z) ^ 2 * (1 + z) -
        396 * r * (r * z) * (1 + z) ^ 2 - 16 * r * (1 + z) ^ 3 +
        52 * (r * z) ^ 3 + 48 * (r * z) ^ 2 * (1 + z) + 36 * (r * z) * (1 + z) ^ 2 -
        32 * (1 + z) ^ 3) := by
    calc
      _ = -(r - 1) ^ 2 * (18 * r ^ 4 * (y * (1 + z)) * (1 + z) ^ 2 - 24 * r ^ 4 * (1 + z) ^ 3 -
            108 * r ^ 3 * (y * (1 + z)) * (1 + z) ^ 2 + 72 * r ^ 3 * (1 + z) ^ 3 +
            25 * r ^ 2 * (y * (1 + z)) ^ 3 - 168 * r ^ 2 * (y * (1 + z)) ^ 2 * (1 + z) +
            657 * r ^ 2 * (y * (1 + z)) * (1 + z) ^ 2 + 112 * r ^ 2 * (1 + z) ^ 3 -
            4 * r * (y * (1 + z)) ^ 3 - 120 * r * (y * (1 + z)) ^ 2 * (1 + z) -
            396 * r * (y * (1 + z)) * (1 + z) ^ 2 - 16 * r * (1 + z) ^ 3 +
            52 * (y * (1 + z)) ^ 3 + 48 * (y * (1 + z)) ^ 2 * (1 + z) +
            36 * (y * (1 + z)) * (1 + z) ^ 2 - 32 * (1 + z) ^ 3) := by ring
      _ = _ := by rw [hy_mul]
  rw [hz_clear]
  set r2 := 250 * (r * (1 + u))
  set u2 := 250 * (1 + u)
  have h250 :
      -(r - 1) ^ 2 * (18 * r ^ 4 * (r * z) * (1 + z) ^ 2 - 24 * r ^ 4 * (1 + z) ^ 3 -
        108 * r ^ 3 * (r * z) * (1 + z) ^ 2 + 72 * r ^ 3 * (1 + z) ^ 3 +
        25 * r ^ 2 * (r * z) ^ 3 - 168 * r ^ 2 * (r * z) ^ 2 * (1 + z) +
        657 * r ^ 2 * (r * z) * (1 + z) ^ 2 + 112 * r ^ 2 * (1 + z) ^ 3 -
        4 * r * (r * z) ^ 3 - 120 * r * (r * z) ^ 2 * (1 + z) -
        396 * r * (r * z) * (1 + z) ^ 2 - 16 * r * (1 + z) ^ 3 +
        52 * (r * z) ^ 3 + 48 * (r * z) ^ 2 * (1 + z) + 36 * (r * z) * (1 + z) ^ 2 -
        32 * (1 + z) ^ 3) * (1 + u) ^ 7 * 61035156250000000 =
      -((r2 - u2) ^ 2) *
        (18 * r2 ^ 5 * z * (1 + z) ^ 2 - 24 * r2 ^ 4 * u2 * (1 + z) ^ 3 -
        108 * r2 ^ 4 * u2 * z * (1 + z) ^ 2 + 72 * r2 ^ 3 * u2 ^ 2 * (1 + z) ^ 3 +
        25 * r2 ^ 5 * z ^ 3 - 168 * r2 ^ 4 * u2 * z ^ 2 * (1 + z) +
        657 * r2 ^ 3 * u2 ^ 2 * z * (1 + z) ^ 2 + 112 * r2 ^ 2 * u2 ^ 3 * (1 + z) ^ 3 -
        4 * r2 ^ 4 * u2 * z ^ 3 - 120 * r2 ^ 3 * u2 ^ 2 * z ^ 2 * (1 + z) -
        396 * r2 ^ 2 * u2 ^ 3 * z * (1 + z) ^ 2 - 16 * r2 * u2 ^ 4 * (1 + z) ^ 3 +
        52 * r2 ^ 3 * u2 ^ 2 * z ^ 3 + 48 * r2 ^ 2 * u2 ^ 3 * z ^ 2 * (1 + z) +
        36 * r2 * u2 ^ 4 * z * (1 + z) ^ 2 - 32 * u2 ^ 5 * (1 + z) ^ 3) := by
    dsimp [r2, u2]; ring
  rw [h250, show r2 = 61 * u from hr_mul]
  dsimp [u2]
  unfold cert_J_hi_int
  ring

private lemma K_hi_in_mul' (r y : ℝ) (hr1 : r ≠ 2) (hr2 : r ^ 2 - 2 * r - 2 ≠ 0) :
    K_hi_in r y * (3 * (2 - r)) =
      3 * (2 - r) * H_hi y r - 4 * (1 + r) * (1 - r) * h_hi y := by
  have h1 : r - 2 ≠ 0 := sub_ne_zero.mpr hr1
  have h2r : 3 * (2 - r) ≠ 0 := by intro h; apply h1; linarith
  have hden : 3 * (r - 2) * (r ^ 2 - 2 * r - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h1) hr2
  have hch : c_hi r * h_hi r = 4 * (1 + r) * (1 - r) / (3 * (2 - r)) := by
    unfold c_hi h_hi H_hi; rw [div_mul_eq_mul_div, div_eq_div_iff hden h2r]; ring
  unfold K_hi_in
  rw [hch]
  calc (H_hi y r - 4 * (1 + r) * (1 - r) / (3 * (2 - r)) * h_hi y) * (3 * (2 - r))
      = 3 * (2 - r) * H_hi y r -
          ((3 * (2 - r)) * (4 * (1 + r) * (1 - r) / (3 * (2 - r)))) * h_hi y := by ring
    _ = 3 * (2 - r) * H_hi y r - 4 * (1 + r) * (1 - r) * h_hi y := by
          rw [mul_div_cancel₀ _ h2r]

private lemma K_hi_out_mul' (r y : ℝ) (hr1 : r ≠ 2) (hr2 : r ^ 2 - 2 * r - 2 ≠ 0) :
    K_hi_out r y * (3 * (2 - r)) =
      3 * (2 - r) * H_hi r y - 4 * (1 + r) * (1 - r) * h_hi y := by
  have h1 : r - 2 ≠ 0 := sub_ne_zero.mpr hr1
  have h2r : 3 * (2 - r) ≠ 0 := by intro h; apply h1; linarith
  have hden : 3 * (r - 2) * (r ^ 2 - 2 * r - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h1) hr2
  have hch : c_hi r * h_hi r = 4 * (1 + r) * (1 - r) / (3 * (2 - r)) := by
    unfold c_hi h_hi H_hi; rw [div_mul_eq_mul_div, div_eq_div_iff hden h2r]; ring
  unfold K_hi_out
  rw [hch]
  calc (H_hi r y - 4 * (1 + r) * (1 - r) / (3 * (2 - r)) * h_hi y) * (3 * (2 - r))
      = 3 * (2 - r) * H_hi r y -
          ((3 * (2 - r)) * (4 * (1 + r) * (1 - r) / (3 * (2 - r)))) * h_hi y := by ring
    _ = 3 * (2 - r) * H_hi r y - 4 * (1 + r) * (1 - r) * h_hi y := by
          rw [mul_div_cancel₀ _ h2r]

private lemma K_hi_neg_mul' (r y : ℝ) (hr1 : r ≠ 2) (hr2 : r ^ 2 - 2 * r - 2 ≠ 0) :
    K_hi_neg r y * (3 * (2 - r)) =
      3 * (2 - r) * H_hi (-r) y - 4 * (1 + r) * (1 - r) * h_hi y := by
  have h1 : r - 2 ≠ 0 := sub_ne_zero.mpr hr1
  have h2r : 3 * (2 - r) ≠ 0 := by intro h; apply h1; linarith
  have hden : 3 * (r - 2) * (r ^ 2 - 2 * r - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h1) hr2
  have hch : c_hi r * h_hi r = 4 * (1 + r) * (1 - r) / (3 * (2 - r)) := by
    unfold c_hi h_hi H_hi; rw [div_mul_eq_mul_div, div_eq_div_iff hden h2r]; ring
  unfold K_hi_neg
  rw [hch]
  calc (H_hi (-r) y - 4 * (1 + r) * (1 - r) / (3 * (2 - r)) * h_hi y) * (3 * (2 - r))
      = 3 * (2 - r) * H_hi (-r) y -
          ((3 * (2 - r)) * (4 * (1 + r) * (1 - r) / (3 * (2 - r)))) * h_hi y := by ring
    _ = 3 * (2 - r) * H_hi (-r) y - 4 * (1 + r) * (1 - r) * h_hi y := by
          rw [mul_div_cancel₀ _ h2r]

set_option maxHeartbeats 1600000 in
private lemma cert_B_hi_identity (z u : ℝ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    let r := ((61 : ℝ) / 250) * u / (1 + u)
    let y := (r + z) / (1 + z)
    (F_hi_in r 0 - F_hi_out r y) * (36 * (r - 2) ^ 2 * (1 + z) ^ 6 * (1 + u) ^ 10) = cert_B_hi z u := by
  intro r y
  have hz1 : 1 + z ≠ 0 := by linarith
  have hu1 : 1 + u ≠ 0 := by linarith
  have hr_nn : 0 ≤ r := div_nonneg (by positivity) (by linarith)
  have hr_le : r ≤ 1 := by dsimp [r]; rw [div_le_one (by linarith)]; linarith
  have hr1 : r ≠ 2 := by linarith
  have hr2 : r ^ 2 - 2 * r - 2 ≠ 0 := by nlinarith
  have hy_mul : y * (1 + z) = r + z := div_mul_cancel₀ _ hz1
  have hr_mul : 250 * (r * (1 + u)) = 61 * u := by rw [div_mul_cancel₀ _ hu1]; ring
  have h_op_r : 250 * ((1 + r) * (1 + u)) = 250 + 311 * u := by
    have : 250 * ((1 + r) * (1 + u)) = 250 * (1 + u) + 250 * (r * (1 + u)) := by ring
    rw [this, hr_mul]; ring
  have h_om_r : 250 * ((1 - r) * (1 + u)) = 250 + 189 * u := by
    have : 250 * ((1 - r) * (1 + u)) = 250 * (1 + u) - 250 * (r * (1 + u)) := by ring
    rw [this, hr_mul]; ring
  have h_2m_r : 250 * ((2 - r) * (1 + u)) = 500 + 439 * u := by
    have : 250 * ((2 - r) * (1 + u)) = 500 * (1 + u) - 250 * (r * (1 + u)) := by ring
    rw [this, hr_mul]; ring
  have h_om_y : 250 * ((1 - y) * (1 + z) * (1 + u)) = 250 + 189 * u := by
    have : (1 - y) * (1 + z) = 1 - r := by rw [sub_mul, one_mul, hy_mul]; ring
    rw [this, h_om_r]
  have h_mid_out : 125000 * ((1 + y - r - (r ^ 2 + y ^ 2) / 2) * (1 + z) ^ 2 * (1 + u) ^ 2) =
      125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (61 * u + 250 * z * (1 + u)) * (1 + z) -
        500 * (61 * u) * (1 + u) * (1 + z) ^ 2 -
        ((61 * u) ^ 2 * (1 + z) ^ 2 + (61 * u + 250 * z * (1 + u)) ^ 2) := by
    calc 125000 * ((1 + y - r - (r ^ 2 + y ^ 2) / 2) * (1 + z) ^ 2 * (1 + u) ^ 2)
        = 125000 * ((1 + z) ^ 2 + (y * (1 + z)) * (1 + z) - r * (1 + z) ^ 2 -
            (r ^ 2 * (1 + z) ^ 2 + (y * (1 + z)) ^ 2) / 2) * (1 + u) ^ 2 := by ring
      _ = 125000 * ((1 + z) ^ 2 + (r + z) * (1 + z) - r * (1 + z) ^ 2 -
            (r ^ 2 * (1 + z) ^ 2 + (r + z) ^ 2) / 2) * (1 + u) ^ 2 := by rw [hy_mul]
      _ = 125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (250 * (r * (1 + u)) + 250 * z * (1 + u)) * (1 + z) -
            500 * (250 * (r * (1 + u))) * (1 + u) * (1 + z) ^ 2 -
            ((250 * (r * (1 + u))) ^ 2 * (1 + z) ^ 2 + (250 * (r * (1 + u)) + 250 * z * (1 + u)) ^ 2) := by ring
      _ = _ := by rw [hr_mul]
  have h_mid_neg : 125000 * ((1 + y - (-r) - ((-r) ^ 2 + y ^ 2) / 2) * (1 + z) ^ 2 * (1 + u) ^ 2) =
      125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (61 * u + 250 * z * (1 + u)) * (1 + z) +
        500 * (61 * u) * (1 + u) * (1 + z) ^ 2 -
        ((61 * u) ^ 2 * (1 + z) ^ 2 + (61 * u + 250 * z * (1 + u)) ^ 2) := by
    calc 125000 * ((1 + y - (-r) - ((-r) ^ 2 + y ^ 2) / 2) * (1 + z) ^ 2 * (1 + u) ^ 2)
        = 125000 * ((1 + z) ^ 2 + (y * (1 + z)) * (1 + z) + r * (1 + z) ^ 2 -
            (r ^ 2 * (1 + z) ^ 2 + (y * (1 + z)) ^ 2) / 2) * (1 + u) ^ 2 := by ring
      _ = 125000 * ((1 + z) ^ 2 + (r + z) * (1 + z) + r * (1 + z) ^ 2 -
            (r ^ 2 * (1 + z) ^ 2 + (r + z) ^ 2) / 2) * (1 + u) ^ 2 := by rw [hy_mul]
      _ = 125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (250 * (r * (1 + u)) + 250 * z * (1 + u)) * (1 + z) +
            500 * (250 * (r * (1 + u))) * (1 + u) * (1 + z) ^ 2 -
            ((250 * (r * (1 + u))) ^ 2 * (1 + z) ^ 2 + (250 * (r * (1 + u)) + 250 * z * (1 + u)) ^ 2) := by ring
      _ = _ := by rw [hr_mul]
  have h_hy : 31250000 * (h_hi y * (1 + z) ^ 3 * (1 + u) ^ 3) =
      (250 + 189 * u) *
        (125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (61 * u + 250 * z * (1 + u)) * (1 + z) -
          (61 * u + 250 * z * (1 + u)) ^ 2) := by
    unfold h_hi H_hi
    calc 31250000 * ((1 + 0) * (1 - y) * (1 + y - 0 - (0 ^ 2 + y ^ 2) / 2) * (1 + z) ^ 3 * (1 + u) ^ 3)
        = (250 * ((1 - y) * (1 + z) * (1 + u))) *
            (125000 * ((1 + z) ^ 2 + (y * (1 + z)) * (1 + z) - (y * (1 + z)) ^ 2 / 2) * (1 + u) ^ 2) := by ring
      _ = (250 + 189 * u) *
            (125000 * ((1 + z) ^ 2 + (r + z) * (1 + z) - (r + z) ^ 2 / 2) * (1 + u) ^ 2) := by rw [h_om_y, hy_mul]
      _ = (250 + 189 * u) *
            (125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (250 * (r * (1 + u)) + 250 * z * (1 + u)) * (1 + z) -
              (250 * (r * (1 + u)) + 250 * z * (1 + u)) ^ 2) := by ring
      _ = _ := by rw [hr_mul]
  have hF_in_mul : F_hi_in r 0 * (3 * (2 - r)) ^ 2 =
      ((K_hi_in r 0 * (3 * (2 - r))) ^ 2 + (K_hi_neg r 0 * (3 * (2 - r))) ^ 2) / 2 := by
    unfold F_hi_in; ring
  have hF_out_mul : F_hi_out r y * (3 * (2 - r)) ^ 2 =
      ((K_hi_out r y * (3 * (2 - r))) ^ 2 + (K_hi_neg r y * (3 * (2 - r))) ^ 2) / 2 := by
    unfold F_hi_out; ring
  have hk0 : 7812500000 * (K_hi_in r 0 * (3 * (2 - r)) * (1 + u) ^ 4) =
      3 * (500 + 439 * u) * (250 + 189 * u) * (125000 * (1 + u) ^ 2 + 500 * (61 * u) * (1 + u) - (61 * u) ^ 2) -
        8 * (250 + 311 * u) * (250 + 189 * u) * (62500 * (1 + u) ^ 2) := by
    rw [K_hi_in_mul' r 0 hr1 hr2]
    unfold h_hi H_hi
    calc 7812500000 * ((3 * (2 - r) * ((1 + 0) * (1 - r) * (1 + r - 0 - (0 ^ 2 + r ^ 2) / 2)) -
            4 * (1 + r) * (1 - r) * ((1 + 0) * (1 - 0) * (1 + 0 - 0 - (0 ^ 2 + 0 ^ 2) / 2))) *
            (1 + u) ^ 4)
        = 3 * (250 * ((2 - r) * (1 + u))) * (250 * ((1 - r) * (1 + u))) *
            (125000 * (1 + u) ^ 2 + 500 * (250 * (r * (1 + u))) * (1 + u) - (250 * (r * (1 + u))) ^ 2) -
            8 * (250 * ((1 + r) * (1 + u))) * (250 * ((1 - r) * (1 + u))) * (62500 * (1 + u) ^ 2) := by ring
      _ = _ := by rw [h_2m_r, h_om_r, hr_mul, h_op_r]
  have hk0n : 7812500000 * (K_hi_neg r 0 * (3 * (2 - r)) * (1 + u) ^ 4) =
      3 * (500 + 439 * u) * (250 + 189 * u) * (125000 * (1 + u) ^ 2 + 500 * (61 * u) * (1 + u) - (61 * u) ^ 2) -
        8 * (250 + 311 * u) * (250 + 189 * u) * (62500 * (1 + u) ^ 2) := by
    rw [K_hi_neg_mul' r 0 hr1 hr2]
    unfold h_hi H_hi
    calc 7812500000 * ((3 * (2 - r) * ((1 + -r) * (1 - 0) * (1 + 0 - -r - ((-r) ^ 2 + 0 ^ 2) / 2)) -
            4 * (1 + r) * (1 - r) * ((1 + 0) * (1 - 0) * (1 + 0 - 0 - (0 ^ 2 + 0 ^ 2) / 2))) *
            (1 + u) ^ 4)
        = 3 * (250 * ((2 - r) * (1 + u))) * (250 * ((1 - r) * (1 + u))) *
            (125000 * (1 + u) ^ 2 + 500 * (250 * (r * (1 + u))) * (1 + u) - (250 * (r * (1 + u))) ^ 2) -
            8 * (250 * ((1 + r) * (1 + u))) * (250 * ((1 - r) * (1 + u))) * (62500 * (1 + u) ^ 2) := by ring
      _ = _ := by rw [h_2m_r, h_om_r, hr_mul, h_op_r]
  have hkout : 1953125000000 * (K_hi_out r y * (3 * (2 - r)) * ((1 + z) ^ 3 * (1 + u) ^ 5)) =
      3 * (500 + 439 * u) * (250 + 311 * u) * (250 + 189 * u) *
        (125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (61 * u + 250 * z * (1 + u)) * (1 + z) -
          500 * (61 * u) * (1 + u) * (1 + z) ^ 2 - ((61 * u) ^ 2 * (1 + z) ^ 2 + (61 * u + 250 * z * (1 + u)) ^ 2)) -
        4 * (250 + 311 * u) * (250 + 189 * u) *
          ((250 + 189 * u) *
            (125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (61 * u + 250 * z * (1 + u)) * (1 + z) -
              (61 * u + 250 * z * (1 + u)) ^ 2)) := by
    rw [K_hi_out_mul' r y hr1 hr2]
    unfold H_hi
    have hA : 1953125000000 * (3 * (2 - r) * ((1 + r) * (1 - y) * (1 + y - r - (r ^ 2 + y ^ 2) / 2)) *
          ((1 + z) ^ 3 * (1 + u) ^ 5)) =
        3 * (250 * ((2 - r) * (1 + u))) * (250 * ((1 + r) * (1 + u))) * (250 * ((1 - y) * (1 + z) * (1 + u))) *
          (125000 * ((1 + y - r - (r ^ 2 + y ^ 2) / 2) * (1 + z) ^ 2 * (1 + u) ^ 2)) := by ring
    have hB : 1953125000000 * (4 * (1 + r) * (1 - r) * h_hi y * ((1 + z) ^ 3 * (1 + u) ^ 5)) =
        4 * (250 * ((1 + r) * (1 + u))) * (250 * ((1 - r) * (1 + u))) *
          (31250000 * (h_hi y * (1 + z) ^ 3 * (1 + u) ^ 3)) := by ring
    rw [sub_mul, mul_sub, hA, hB, h_2m_r, h_op_r, h_om_y, h_mid_out, h_om_r, h_hy]
  have hkneg : 1953125000000 * (K_hi_neg r y * (3 * (2 - r)) * ((1 + z) ^ 3 * (1 + u) ^ 5)) =
      3 * (500 + 439 * u) * (250 + 189 * u) * (250 + 189 * u) *
        (125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (61 * u + 250 * z * (1 + u)) * (1 + z) +
          500 * (61 * u) * (1 + u) * (1 + z) ^ 2 - ((61 * u) ^ 2 * (1 + z) ^ 2 + (61 * u + 250 * z * (1 + u)) ^ 2)) -
        4 * (250 + 311 * u) * (250 + 189 * u) *
          ((250 + 189 * u) *
            (125000 * (1 + u) ^ 2 * (1 + z) ^ 2 + 500 * (1 + u) * (61 * u + 250 * z * (1 + u)) * (1 + z) -
              (61 * u + 250 * z * (1 + u)) ^ 2)) := by
    rw [K_hi_neg_mul' r y hr1 hr2]
    unfold H_hi
    have hA : 1953125000000 * (3 * (2 - r) * ((1 + -r) * (1 - y) * (1 + y - -r - ((-r) ^ 2 + y ^ 2) / 2)) *
          ((1 + z) ^ 3 * (1 + u) ^ 5)) =
        3 * (250 * ((2 - r) * (1 + u))) * (250 * ((1 - r) * (1 + u))) * (250 * ((1 - y) * (1 + z) * (1 + u))) *
          (125000 * ((1 + y - (-r) - ((-r) ^ 2 + y ^ 2) / 2) * (1 + z) ^ 2 * (1 + u) ^ 2)) := by ring
    have hB : 1953125000000 * (4 * (1 + r) * (1 - r) * h_hi y * ((1 + z) ^ 3 * (1 + u) ^ 5)) =
        4 * (250 * ((1 + r) * (1 + u))) * (250 * ((1 - r) * (1 + u))) *
          (31250000 * (h_hi y * (1 + z) ^ 3 * (1 + u) ^ 3)) := by ring
    rw [sub_mul, mul_sub, hA, hB, h_2m_r, h_om_r, h_om_y, h_mid_neg, h_op_r, h_hy]
  unfold cert_B_hi
  apply mul_right_cancel₀ (by norm_num : (953674316406250000000000 : ℝ) ≠ 0)
  rw [div_mul_cancel₀ _ (by norm_num)]
  have hmain :
      (F_hi_in r 0 - F_hi_out r y) * (36 * (r - 2) ^ 2 * (1 + z) ^ 6 * (1 + u) ^ 10) *
        953674316406250000000000 =
      ((((7812500000 * (K_hi_in r 0 * (3 * (2 - r)) * (1 + u) ^ 4)) ^ 2 +
         (7812500000 * (K_hi_neg r 0 * (3 * (2 - r)) * (1 + u) ^ 4)) ^ 2) *
          (250 * (1 + u)) ^ 2 * (1 + z) ^ 6) -
       ((1953125000000 * (K_hi_out r y * (3 * (2 - r)) * ((1 + z) ^ 3 * (1 + u) ^ 5))) ^ 2 +
        (1953125000000 * (K_hi_neg r y * (3 * (2 - r)) * ((1 + z) ^ 3 * (1 + u) ^ 5))) ^ 2)) / 2 := by
    calc (F_hi_in r 0 - F_hi_out r y) * (36 * (r - 2) ^ 2 * (1 + z) ^ 6 * (1 + u) ^ 10) *
          953674316406250000000000
        = (F_hi_in r 0 * (3 * (2 - r)) ^ 2 - F_hi_out r y * (3 * (2 - r)) ^ 2) *
            (4 * (1 + z) ^ 6 * (1 + u) ^ 10) * 953674316406250000000000 := by ring
      _ = _ := by rw [hF_in_mul, hF_out_mul]; ring
  rw [hmain, hk0, hk0n, hkout, hkneg]
  apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [div_mul_cancel₀ _ (by norm_num)]
  unfold cert_B_hi_int
  ring

private lemma hi_outer_aux (r y : ℝ)
    (hr0 : 0 ≤ r) (hrR : r < 61 / 250) (hry : r ≤ y) (hy1 : y ≤ 1) :
    F_hi_out r y ≤ F_hi_in r 0 := by
  have hu_pos : (61 : ℝ) / 250 - r > 0 := by linarith
  set u := r / ((61 : ℝ) / 250 - r)
  have hu0 : 0 ≤ u := div_nonneg hr0 hu_pos.le
  have hu1 : 1 + u > 0 := by linarith
  have hr_eq : r = ((61 : ℝ) / 250) * u / (1 + u) :=
    mobius_r_eq' ((61 : ℝ) / 250) r u hu_pos.ne' hu1.ne' rfl
  by_cases hy_eq : y = 1
  · subst hy_eq
    have h1 : K_hi_out r 1 = 0 := by unfold K_hi_out h_hi H_hi; ring
    have h2 : K_hi_neg r 1 = 0 := by unfold K_hi_neg h_hi H_hi; ring
    have hfout : F_hi_out r 1 = 0 := by unfold F_hi_out; rw [h1, h2]; ring
    rw [hfout]
    unfold F_hi_in
    positivity
  · have hy_lt : y < 1 := lt_of_le_of_ne hy1 hy_eq
    have hz_pos : 1 - y > 0 := by linarith
    set z := (y - r) / (1 - y)
    have hz0 : 0 ≤ z := div_nonneg (by linarith) hz_pos.le
    have hz1 : 1 + z > 0 := by linarith
    have hy_eq_z : y = (r + z) / (1 + z) :=
      mobius_y_out_eq' r y z hz_pos.ne' hz1.ne' rfl
    have hid := cert_B_hi_identity z u hz0 hu0
    dsimp only at hid
    rw [← hr_eq, ← hy_eq_z] at hid
    have hnn : 0 ≤ cert_B_hi z u := cert_B_hi_nonneg z u hz0 hu0
    have hr2_pos : 0 < (r - 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hden_pos : 0 < 36 * (r - 2) ^ 2 * (1 + z) ^ 6 * (1 + u) ^ 10 := by positivity
    have hdiff : 0 ≤ F_hi_in r 0 - F_hi_out r y := by
      have hprod : 0 ≤ (F_hi_in r 0 - F_hi_out r y) * (36 * (r - 2) ^ 2 * (1 + z) ^ 6 * (1 + u) ^ 10) := by
        rw [hid]; exact hnn
      have h1 : 0 ≤ (F_hi_in r 0 - F_hi_out r y) * (36 * (r - 2) ^ 2 * (1 + z) ^ 6 * (1 + u) ^ 10) /
          (36 * (r - 2) ^ 2 * (1 + z) ^ 6 * (1 + u) ^ 10) := div_nonneg hprod hden_pos.le
      rwa [mul_div_cancel_right₀ _ hden_pos.ne'] at h1
    linarith

theorem beam_global_positivity_hinged (r y : ℝ)
    (hr0 : 0 ≤ r) (hrR : r ≤ 61 / 250) (hP : P_hi r ≤ 0)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (y ≤ r → F_hi_in r y ≤ F_hi_in r 0) ∧
    (r ≤ y → F_hi_out r y ≤ F_hi_in r 0) := by
  have hr_ne : r ≠ 61 / 250 := by
    intro h; rw [h] at hP; unfold P_hi at hP; norm_num at hP
  have hr_lt : r < 61 / 250 := lt_of_le_of_ne hrR hr_ne
  refine ⟨?_, ?_⟩
  · intro hyr
    by_cases hy_eq : y = r
    · subst hy_eq
      have hsame : F_hi_in y y = F_hi_out y y := by
        unfold F_hi_in F_hi_out K_hi_in K_hi_out; ring
      rw [hsame]
      exact hi_outer_aux y y hr0 hr_lt le_rfl hy1
    · have hy_lt : y < r := lt_of_le_of_ne hyr hy_eq
      have hu_pos : (61 : ℝ) / 250 - r > 0 := by linarith
      set u := r / ((61 : ℝ) / 250 - r)
      have hu0 : 0 ≤ u := div_nonneg hr0 hu_pos.le
      have hu1 : 1 + u > 0 := by linarith
      have hr_eq : r = ((61 : ℝ) / 250) * u / (1 + u) :=
        mobius_r_eq' ((61 : ℝ) / 250) r u hu_pos.ne' hu1.ne' rfl
      have hz_pos : r - y > 0 := by linarith
      set z := y / (r - y)
      have hz0 : 0 ≤ z := div_nonneg hy0 hz_pos.le
      have hz1 : 1 + z > 0 := by linarith
      have hy_eq_z : y = r * z / (1 + z) :=
        mobius_r_eq' r y z hz_pos.ne' hz1.ne' rfl
      have hidJ := cert_J_hi_identity z u hz0 hu0
      dsimp only at hidJ
      rw [← hr_eq, ← hy_eq_z] at hidJ
      have hJnn : 0 ≤ cert_J_hi z u := cert_J_hi_nonneg z u hz0 hu0
      have hr2_pos : 0 < (r - 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
      have hdenJ : 0 < 36 * (r - 2) ^ 2 * (1 + z) ^ 3 * (1 + u) ^ 7 := by positivity
      have hJ : 0 ≤ J_hi r y := by
        have hprod : 0 ≤ J_hi r y * (36 * (r - 2) ^ 2 * (1 + z) ^ 3 * (1 + u) ^ 7) := by
          rw [hidJ]; exact hJnn
        have h1 : 0 ≤ J_hi r y * (36 * (r - 2) ^ 2 * (1 + z) ^ 3 * (1 + u) ^ 7) /
            (36 * (r - 2) ^ 2 * (1 + z) ^ 3 * (1 + u) ^ 7) := div_nonneg hprod hdenJ.le
        rwa [mul_div_cancel_right₀ _ hdenJ.ne'] at h1
      have hr1 : r ≠ 2 := by linarith
      have hr2 : r ^ 2 - 2 * r - 2 ≠ 0 := by nlinarith
      have hr3 : 3 * r ^ 3 - 12 * r ^ 2 - 2 * r + 4 ≠ 0 := by nlinarith
      have hstat := (hinged_stationary_and_split_poly r y hr1 hr2 hr3).2.2
      have hterm1 : 0 ≤ (-((1 - r) ^ 2 * P_hi r) / (12 * (r - 2) ^ 2)) * y ^ 2 := by
        have hP_neg : 0 ≤ -P_hi r := by linarith
        have h1r2 : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
        have hy2 : 0 ≤ y ^ 2 := sq_nonneg _
        have hden : 0 < 12 * (r - 2) ^ 2 := by positivity
        have : -((1 - r) ^ 2 * P_hi r) / (12 * (r - 2) ^ 2) =
            ((1 - r) ^ 2 * (-P_hi r)) / (12 * (r - 2) ^ 2) := by ring
        rw [this]
        exact mul_nonneg (div_nonneg (mul_nonneg h1r2 hP_neg) hden.le) hy2
      have hterm2 : 0 ≤ y ^ 3 * J_hi r y := mul_nonneg (pow_nonneg hy0 3) hJ
      linarith
  · intro hry
    exact hi_outer_aux r y hr0 hr_lt hry hy1

end BeamMinimax
