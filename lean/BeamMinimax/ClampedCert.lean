import BeamMinimax.Stationary
import BeamMinimax.Certificates

namespace BeamMinimax

private lemma mobius_r_eq (R r u : ℝ) (hden : R - r ≠ 0) (hu1 : 1 + u ≠ 0)
    (hu : u = r / (R - r)) : r = R * u / (1 + u) := by
  have hu_mul : u * (R - r) = r := by rw [hu, div_mul_cancel₀ _ hden]
  rw [eq_div_iff hu1]
  apply mul_right_cancel₀ hden
  calc r * (1 + u) * (R - r)
      = r * (R - r) + r * (u * (R - r)) := by ring
    _ = r * (R - r) + r * r := by rw [hu_mul]
    _ = R * (u * (R - r)) := by rw [hu_mul]; ring
    _ = R * u * (R - r) := by ring

private lemma mobius_y_out_eq (r y z : ℝ) (hden : 1 - y ≠ 0) (hz1 : 1 + z ≠ 0)
    (hz : z = (y - r) / (1 - y)) : y = (r + z) / (1 + z) := by
  have hz_mul : z * (1 - y) = y - r := by rw [hz, div_mul_cancel₀ _ hden]
  rw [eq_div_iff hz1]
  apply mul_right_cancel₀ hden
  calc y * (1 + z) * (1 - y)
      = y * (1 - y) + y * (z * (1 - y)) := by ring
    _ = y * (1 - y) + y * (y - r) := by rw [hz_mul]
    _ = r * (1 - y) + (y - r) := by ring
    _ = (r + z) * (1 - y) := by rw [← hz_mul]; ring

private lemma c_h_cl_eq' (r : ℝ) (hr1 : r ≠ 1) (hr2 : 2 * r + 1 ≠ 0) :
    c_cl r * h_cl r = (1 + r) ^ 2 * (1 - r) / 2 := by
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hden : 2 * (r - 1) * (2 * r + 1) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h1) hr2
  unfold c_cl h_cl H_cl
  rw [div_mul_eq_mul_div, div_eq_div_iff hden two_ne_zero]
  ring

private lemma cert_J_cl_nonneg (z u : ℝ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    0 ≤ cert_J_cl z u := by
  unfold cert_J_cl
  refine div_nonneg ?_ (by norm_num)
  unfold cert_J_cl_int
  positivity

private lemma cert_B_cl_nonneg (z u : ℝ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    0 ≤ cert_B_cl z u := by
  unfold cert_B_cl
  refine div_nonneg ?_ (by norm_num)
  unfold cert_B_cl_int
  positivity

set_option maxHeartbeats 1600000 in
private lemma cert_J_cl_identity (z u : ℝ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    let r := ((39 : ℝ) / 200) * u / (1 + u)
    let y := r * z / (1 + z)
    J_cl r y * (4 * (1 + z) ^ 3 * (1 + u) ^ 9) = cert_J_cl z u := by
  intro r y
  have hz1 : 1 + z ≠ 0 := by linarith
  have hu1 : 1 + u ≠ 0 := by linarith
  have hy_mul : y * (1 + z) = r * z := div_mul_cancel₀ _ hz1
  have hr_mul : 200 * (r * (1 + u)) = 39 * u := by
    rw [div_mul_cancel₀ _ hu1]; ring
  unfold cert_J_cl
  apply mul_right_cancel₀ (by norm_num : (64000000000000000000 : ℝ) ≠ 0)
  rw [div_mul_cancel₀ _ (by norm_num)]
  have hJ_poly : J_cl r y * (4 * (1 + z) ^ 3 * (1 + u) ^ 9) * 64000000000000000000 =
      (J_cl r y * 4) * (1 + z) ^ 3 * (1 + u) ^ 9 * 64000000000000000000 := by ring
  rw [hJ_poly]
  have hJ4 : J_cl r y * 4 =
      -(r - 1) ^ 2 * (8 * r ^ 4 * y ^ 3 - 12 * r ^ 4 * y ^ 2 - 15 * r ^ 4 * y + 20 * r ^ 4 +
        24 * r ^ 3 * y ^ 3 - 72 * r ^ 3 * y ^ 2 + 72 * r ^ 3 * y + 40 * r ^ 3 +
        12 * r ^ 2 * y ^ 3 - 96 * r ^ 2 * y ^ 2 + 198 * r ^ 2 * y + 16 * r ^ 2 -
        24 * r * y ^ 2 - 120 * r * y - 8 * r + 20 * y ^ 3 + 12 * y ^ 2 + 9 * y - 4) := by
    unfold J_cl; ring
  rw [hJ4]
  have hz_clear :
      -(r - 1) ^ 2 * (8 * r ^ 4 * y ^ 3 - 12 * r ^ 4 * y ^ 2 - 15 * r ^ 4 * y + 20 * r ^ 4 +
        24 * r ^ 3 * y ^ 3 - 72 * r ^ 3 * y ^ 2 + 72 * r ^ 3 * y + 40 * r ^ 3 +
        12 * r ^ 2 * y ^ 3 - 96 * r ^ 2 * y ^ 2 + 198 * r ^ 2 * y + 16 * r ^ 2 -
        24 * r * y ^ 2 - 120 * r * y - 8 * r + 20 * y ^ 3 + 12 * y ^ 2 + 9 * y - 4) * (1 + z) ^ 3 =
      -(r - 1) ^ 2 * (8 * r ^ 4 * (r * z) ^ 3 - 12 * r ^ 4 * (r * z) ^ 2 * (1 + z) -
        15 * r ^ 4 * (r * z) * (1 + z) ^ 2 + 20 * r ^ 4 * (1 + z) ^ 3 +
        24 * r ^ 3 * (r * z) ^ 3 - 72 * r ^ 3 * (r * z) ^ 2 * (1 + z) +
        72 * r ^ 3 * (r * z) * (1 + z) ^ 2 + 40 * r ^ 3 * (1 + z) ^ 3 +
        12 * r ^ 2 * (r * z) ^ 3 - 96 * r ^ 2 * (r * z) ^ 2 * (1 + z) +
        198 * r ^ 2 * (r * z) * (1 + z) ^ 2 + 16 * r ^ 2 * (1 + z) ^ 3 -
        24 * r * (r * z) ^ 2 * (1 + z) - 120 * r * (r * z) * (1 + z) ^ 2 - 8 * r * (1 + z) ^ 3 +
        20 * (r * z) ^ 3 + 12 * (r * z) ^ 2 * (1 + z) + 9 * (r * z) * (1 + z) ^ 2 -
        4 * (1 + z) ^ 3) := by
    calc
      _ = -(r - 1) ^ 2 * (8 * r ^ 4 * (y * (1 + z)) ^ 3 -
            12 * r ^ 4 * (y * (1 + z)) ^ 2 * (1 + z) -
            15 * r ^ 4 * (y * (1 + z)) * (1 + z) ^ 2 + 20 * r ^ 4 * (1 + z) ^ 3 +
            24 * r ^ 3 * (y * (1 + z)) ^ 3 - 72 * r ^ 3 * (y * (1 + z)) ^ 2 * (1 + z) +
            72 * r ^ 3 * (y * (1 + z)) * (1 + z) ^ 2 + 40 * r ^ 3 * (1 + z) ^ 3 +
            12 * r ^ 2 * (y * (1 + z)) ^ 3 - 96 * r ^ 2 * (y * (1 + z)) ^ 2 * (1 + z) +
            198 * r ^ 2 * (y * (1 + z)) * (1 + z) ^ 2 + 16 * r ^ 2 * (1 + z) ^ 3 -
            24 * r * (y * (1 + z)) ^ 2 * (1 + z) - 120 * r * (y * (1 + z)) * (1 + z) ^ 2 -
            8 * r * (1 + z) ^ 3 + 20 * (y * (1 + z)) ^ 3 + 12 * (y * (1 + z)) ^ 2 * (1 + z) +
            9 * (y * (1 + z)) * (1 + z) ^ 2 - 4 * (1 + z) ^ 3) := by ring
      _ = _ := by rw [hy_mul]
  rw [hz_clear]
  set r2 := 200 * (r * (1 + u))
  set u2 := 200 * (1 + u)
  have h200 :
      -(r - 1) ^ 2 * (8 * r ^ 4 * (r * z) ^ 3 - 12 * r ^ 4 * (r * z) ^ 2 * (1 + z) -
        15 * r ^ 4 * (r * z) * (1 + z) ^ 2 + 20 * r ^ 4 * (1 + z) ^ 3 +
        24 * r ^ 3 * (r * z) ^ 3 - 72 * r ^ 3 * (r * z) ^ 2 * (1 + z) +
        72 * r ^ 3 * (r * z) * (1 + z) ^ 2 + 40 * r ^ 3 * (1 + z) ^ 3 +
        12 * r ^ 2 * (r * z) ^ 3 - 96 * r ^ 2 * (r * z) ^ 2 * (1 + z) +
        198 * r ^ 2 * (r * z) * (1 + z) ^ 2 + 16 * r ^ 2 * (1 + z) ^ 3 -
        24 * r * (r * z) ^ 2 * (1 + z) - 120 * r * (r * z) * (1 + z) ^ 2 - 8 * r * (1 + z) ^ 3 +
        20 * (r * z) ^ 3 + 12 * (r * z) ^ 2 * (1 + z) + 9 * (r * z) * (1 + z) ^ 2 -
        4 * (1 + z) ^ 3) * (1 + u) ^ 9 * 64000000000000000000 * 8 =
      -((r2 - u2) ^ 2) *
        (8 * r2 ^ 7 * z ^ 3 - 12 * r2 ^ 6 * u2 * z ^ 2 * (1 + z) -
        15 * r2 ^ 5 * u2 ^ 2 * z * (1 + z) ^ 2 + 20 * r2 ^ 4 * u2 ^ 3 * (1 + z) ^ 3 +
        24 * r2 ^ 6 * u2 * z ^ 3 - 72 * r2 ^ 5 * u2 ^ 2 * z ^ 2 * (1 + z) +
        72 * r2 ^ 4 * u2 ^ 3 * z * (1 + z) ^ 2 + 40 * r2 ^ 3 * u2 ^ 4 * (1 + z) ^ 3 +
        12 * r2 ^ 5 * u2 ^ 2 * z ^ 3 - 96 * r2 ^ 4 * u2 ^ 3 * z ^ 2 * (1 + z) +
        198 * r2 ^ 3 * u2 ^ 4 * z * (1 + z) ^ 2 + 16 * r2 ^ 2 * u2 ^ 5 * (1 + z) ^ 3 -
        24 * r2 ^ 3 * u2 ^ 4 * z ^ 2 * (1 + z) - 120 * r2 ^ 2 * u2 ^ 5 * z * (1 + z) ^ 2 -
        8 * r2 * u2 ^ 6 * (1 + z) ^ 3 + 20 * r2 ^ 3 * u2 ^ 4 * z ^ 3 +
        12 * r2 ^ 2 * u2 ^ 5 * z ^ 2 * (1 + z) + 9 * r2 * u2 ^ 6 * z * (1 + z) ^ 2 -
        4 * u2 ^ 7 * (1 + z) ^ 3) := by
    dsimp [r2, u2]; ring
  apply mul_right_cancel₀ (by norm_num : (8 : ℝ) ≠ 0)
  rw [h200, show r2 = 39 * u from hr_mul]
  dsimp [u2]
  unfold cert_J_cl_int
  ring

set_option maxHeartbeats 1600000 in
private lemma cert_B_cl_identity (z u : ℝ) (hz : 0 ≤ z) (hu : 0 ≤ u) :
    let r := ((39 : ℝ) / 200) * u / (1 + u)
    let y := (r + z) / (1 + z)
    (F_cl_in r 0 - F_cl_out r y) * (4 * (1 + z) ^ 6 * (1 + u) ^ 12) = cert_B_cl z u := by
  intro r y
  have hz1 : 1 + z ≠ 0 := by linarith
  have hu1 : 1 + u ≠ 0 := by linarith
  have hr1 : r ≠ 1 := by
    dsimp [r]; intro h
    have h1 : ((39 : ℝ) / 200) * u = 1 * (1 + u) := (div_eq_iff hu1).mp h
    linarith
  have hr2 : 2 * r + 1 ≠ 0 := by
    dsimp [r]; have hnn : 0 ≤ r := div_nonneg (by positivity) (by linarith); linarith
  have hy_mul : y * (1 + z) = r + z := div_mul_cancel₀ _ hz1
  have hr_mul : 200 * (r * (1 + u)) = 39 * u := by rw [div_mul_cancel₀ _ hu1]; ring
  have h_op_r : 200 * ((1 + r) * (1 + u)) = 200 + 239 * u := by
    have : 200 * ((1 + r) * (1 + u)) = 200 * (1 + u) + 200 * (r * (1 + u)) := by ring
    rw [this, hr_mul]; ring
  have h_om_r : 200 * ((1 - r) * (1 + u)) = 200 + 161 * u := by
    have : 200 * ((1 - r) * (1 + u)) = 200 * (1 + u) - 200 * (r * (1 + u)) := by ring
    rw [this, hr_mul]; ring
  have h_om_y : 200 * ((1 - y) * (1 + z) * (1 + u)) = 200 + 161 * u := by
    have : (1 - y) * (1 + z) = 1 - r := by rw [sub_mul, one_mul, hy_mul]; ring
    rw [this, h_om_r]
  have h_mid_out : 40000 * ((1 + 2 * y - 2 * r - r * y) * (1 + z) * (1 + u) ^ 2) =
      40000 * (1 + u) ^ 2 * (1 + z) + 400 * (1 + u) * (39 * u + 200 * z * (1 + u)) -
        400 * (39 * u) * (1 + u) * (1 + z) - (39 * u) * (39 * u + 200 * z * (1 + u)) := by
    calc 40000 * ((1 + 2 * y - 2 * r - r * y) * (1 + z) * (1 + u) ^ 2)
        = 40000 * ((1 + z) + 2 * (y * (1 + z)) - 2 * r * (1 + z) - r * (y * (1 + z))) * (1 + u) ^ 2 := by ring
      _ = 40000 * ((1 + z) + 2 * (r + z) - 2 * r * (1 + z) - r * (r + z)) * (1 + u) ^ 2 := by rw [hy_mul]
      _ = 40000 * (1 + u) ^ 2 * (1 + z) + 400 * (1 + u) * (200 * (r * (1 + u)) + 200 * z * (1 + u)) -
            400 * (200 * (r * (1 + u))) * (1 + u) * (1 + z) -
            (200 * (r * (1 + u))) * (200 * (r * (1 + u)) + 200 * z * (1 + u)) := by ring
      _ = _ := by rw [hr_mul]
  have h_mid_neg : 40000 * ((1 + 2 * y - 2 * (-r) - (-r) * y) * (1 + z) * (1 + u) ^ 2) =
      40000 * (1 + u) ^ 2 * (1 + z) + 400 * (1 + u) * (39 * u + 200 * z * (1 + u)) +
        400 * (39 * u) * (1 + u) * (1 + z) + (39 * u) * (39 * u + 200 * z * (1 + u)) := by
    calc 40000 * ((1 + 2 * y - 2 * (-r) - (-r) * y) * (1 + z) * (1 + u) ^ 2)
        = 40000 * ((1 + z) + 2 * (y * (1 + z)) + 2 * r * (1 + z) + r * (y * (1 + z))) * (1 + u) ^ 2 := by ring
      _ = 40000 * ((1 + z) + 2 * (r + z) + 2 * r * (1 + z) + r * (r + z)) * (1 + u) ^ 2 := by rw [hy_mul]
      _ = 40000 * (1 + u) ^ 2 * (1 + z) + 400 * (1 + u) * (200 * (r * (1 + u)) + 200 * z * (1 + u)) +
            400 * (200 * (r * (1 + u))) * (1 + u) * (1 + z) +
            (200 * (r * (1 + u))) * (200 * (r * (1 + u)) + 200 * z * (1 + u)) := by ring
      _ = _ := by rw [hr_mul]
  have h_hy : 8000000 * (h_cl y * (1 + z) ^ 3 * (1 + u) ^ 3) =
      (200 + 161 * u) ^ 2 * (200 * (1 + u) * (1 + z) + 2 * (39 * u + 200 * z * (1 + u))) := by
    unfold h_cl H_cl
    calc 8000000 * ((1 + 0) ^ 2 * (1 - y) ^ 2 * (1 + 2 * y - 2 * 0 - 0 * y) * (1 + z) ^ 3 * (1 + u) ^ 3)
        = (200 * ((1 - y) * (1 + z) * (1 + u))) ^ 2 *
            (200 * ((1 + z) + 2 * (y * (1 + z))) * (1 + u)) := by ring
      _ = (200 + 161 * u) ^ 2 * (200 * ((1 + z) + 2 * (r + z)) * (1 + u)) := by rw [h_om_y, hy_mul]
      _ = (200 + 161 * u) ^ 2 * (200 * (1 + u) * (1 + z) + 2 * (200 * (r * (1 + u)) + 200 * z * (1 + u))) := by ring
      _ = _ := by rw [hr_mul]
  have hF0 : F_cl_in r 0 =
      ((2 * H_cl 0 r - (1 + r) ^ 2 * (1 - r)) ^ 2 + (2 * H_cl (-r) 0 - (1 + r) ^ 2 * (1 - r)) ^ 2) / 8 := by
    unfold F_cl_in K_cl_in K_cl_neg; rw [c_h_cl_eq' r hr1 hr2]
    have hh0 : h_cl 0 = 1 := by unfold h_cl H_cl; ring
    rw [hh0]; ring
  have hFy : F_cl_out r y =
      ((2 * H_cl r y - (1 + r) ^ 2 * (1 - r) * h_cl y) ^ 2 +
       (2 * H_cl (-r) y - (1 + r) ^ 2 * (1 - r) * h_cl y) ^ 2) / 8 := by
    unfold F_cl_out K_cl_out K_cl_neg; rw [c_h_cl_eq' r hr1 hr2]; ring
  have hk0 : 8000000 * ((2 * H_cl 0 r - (1 + r) ^ 2 * (1 - r)) * (1 + u) ^ 3) =
      2 * ((200 + 161 * u) ^ 2 * (200 * (1 + u) + 2 * (39 * u))) -
        (200 + 239 * u) ^ 2 * (200 + 161 * u) := by
    unfold H_cl
    calc 8000000 * ((2 * ((1 + 0) ^ 2 * (1 - r) ^ 2 * (1 + 2 * r - 2 * 0 - 0 * r)) - (1 + r) ^ 2 * (1 - r)) * (1 + u) ^ 3)
        = 2 * ((200 * ((1 - r) * (1 + u))) ^ 2 * (200 * (1 + u) + 2 * (200 * (r * (1 + u))))) -
            (200 * ((1 + r) * (1 + u))) ^ 2 * (200 * ((1 - r) * (1 + u))) := by ring
      _ = _ := by rw [h_om_r, hr_mul, h_op_r]
  have hk0n : 8000000 * ((2 * H_cl (-r) 0 - (1 + r) ^ 2 * (1 - r)) * (1 + u) ^ 3) =
      2 * ((200 + 161 * u) ^ 2 * (200 * (1 + u) + 2 * (39 * u))) -
        (200 + 239 * u) ^ 2 * (200 + 161 * u) := by
    unfold H_cl
    calc 8000000 * ((2 * ((1 + -r) ^ 2 * (1 - 0) ^ 2 * (1 + 2 * 0 - 2 * -r - -r * 0)) - (1 + r) ^ 2 * (1 - r)) * (1 + u) ^ 3)
        = 2 * ((200 * ((1 - r) * (1 + u))) ^ 2 * (200 * (1 + u) + 2 * (200 * (r * (1 + u))))) -
            (200 * ((1 + r) * (1 + u))) ^ 2 * (200 * ((1 - r) * (1 + u))) := by ring
      _ = _ := by rw [h_om_r, hr_mul, h_op_r]
  have hkout : 64000000000000 * ((2 * H_cl r y - (1 + r) ^ 2 * (1 - r) * h_cl y) * ((1 + z) ^ 3 * (1 + u) ^ 6)) =
      2 * ((200 + 239 * u) ^ 2 * (200 + 161 * u) ^ 2 *
        (40000 * (1 + u) ^ 2 * (1 + z) + 400 * (1 + u) * (39 * u + 200 * z * (1 + u)) -
          400 * (39 * u) * (1 + u) * (1 + z) - (39 * u) * (39 * u + 200 * z * (1 + u)))) -
        (200 + 239 * u) ^ 2 * (200 + 161 * u) *
          ((200 + 161 * u) ^ 2 * (200 * (1 + u) * (1 + z) + 2 * (39 * u + 200 * z * (1 + u)))) := by
    unfold H_cl
    have hA : 64000000000000 * ((1 + r) ^ 2 * (1 - y) ^ 2 * (1 + 2 * y - 2 * r - r * y) * ((1 + z) ^ 3 * (1 + u) ^ 6)) =
        (200 * ((1 + r) * (1 + u))) ^ 2 * (200 * ((1 - y) * (1 + z) * (1 + u))) ^ 2 *
          (40000 * ((1 + 2 * y - 2 * r - r * y) * (1 + z) * (1 + u) ^ 2)) := by ring
    have hB : 64000000000000 * ((1 + r) ^ 2 * (1 - r) * h_cl y * ((1 + z) ^ 3 * (1 + u) ^ 6)) =
        (200 * ((1 + r) * (1 + u))) ^ 2 * (200 * ((1 - r) * (1 + u))) *
          (8000000 * (h_cl y * (1 + z) ^ 3 * (1 + u) ^ 3)) := by ring
    calc 64000000000000 * ((2 * ((1 + r) ^ 2 * (1 - y) ^ 2 * (1 + 2 * y - 2 * r - r * y)) - (1 + r) ^ 2 * (1 - r) * h_cl y) * ((1 + z) ^ 3 * (1 + u) ^ 6))
        = 2 * (64000000000000 * ((1 + r) ^ 2 * (1 - y) ^ 2 * (1 + 2 * y - 2 * r - r * y) * ((1 + z) ^ 3 * (1 + u) ^ 6))) -
            64000000000000 * ((1 + r) ^ 2 * (1 - r) * h_cl y * ((1 + z) ^ 3 * (1 + u) ^ 6)) := by ring
      _ = _ := by rw [hA, hB, h_op_r, h_om_y, h_mid_out, h_om_r, h_hy]
  have hkneg : 64000000000000 * ((2 * H_cl (-r) y - (1 + r) ^ 2 * (1 - r) * h_cl y) * ((1 + z) ^ 3 * (1 + u) ^ 6)) =
      2 * ((200 + 161 * u) ^ 2 * (200 + 161 * u) ^ 2 *
        (40000 * (1 + u) ^ 2 * (1 + z) + 400 * (1 + u) * (39 * u + 200 * z * (1 + u)) +
          400 * (39 * u) * (1 + u) * (1 + z) + (39 * u) * (39 * u + 200 * z * (1 + u)))) -
        (200 + 239 * u) ^ 2 * (200 + 161 * u) *
          ((200 + 161 * u) ^ 2 * (200 * (1 + u) * (1 + z) + 2 * (39 * u + 200 * z * (1 + u)))) := by
    unfold H_cl
    have hA : 64000000000000 * ((1 + -r) ^ 2 * (1 - y) ^ 2 * (1 + 2 * y - 2 * -r - -r * y) * ((1 + z) ^ 3 * (1 + u) ^ 6)) =
        (200 * ((1 - r) * (1 + u))) ^ 2 * (200 * ((1 - y) * (1 + z) * (1 + u))) ^ 2 *
          (40000 * ((1 + 2 * y - 2 * (-r) - (-r) * y) * (1 + z) * (1 + u) ^ 2)) := by ring
    have hB : 64000000000000 * ((1 + r) ^ 2 * (1 - r) * h_cl y * ((1 + z) ^ 3 * (1 + u) ^ 6)) =
        (200 * ((1 + r) * (1 + u))) ^ 2 * (200 * ((1 - r) * (1 + u))) *
          (8000000 * (h_cl y * (1 + z) ^ 3 * (1 + u) ^ 3)) := by ring
    calc 64000000000000 * ((2 * ((1 + -r) ^ 2 * (1 - y) ^ 2 * (1 + 2 * y - 2 * -r - -r * y)) - (1 + r) ^ 2 * (1 - r) * h_cl y) * ((1 + z) ^ 3 * (1 + u) ^ 6))
        = 2 * (64000000000000 * ((1 + -r) ^ 2 * (1 - y) ^ 2 * (1 + 2 * y - 2 * -r - -r * y) * ((1 + z) ^ 3 * (1 + u) ^ 6))) -
            64000000000000 * ((1 + r) ^ 2 * (1 - r) * h_cl y * ((1 + z) ^ 3 * (1 + u) ^ 6)) := by ring
      _ = _ := by rw [hA, hB, h_om_r, h_om_y, h_mid_neg, h_op_r, h_hy]
  unfold cert_B_cl
  apply mul_right_cancel₀ (by norm_num : (1024000000000000000000000000 : ℝ) ≠ 0)
  have h_rhs : cert_B_cl_int z u / 512000000000000000000000000 * 1024000000000000000000000000 =
      2 * cert_B_cl_int z u := by
    rw [div_mul_eq_mul_div, div_eq_iff (by norm_num)]; ring
  rw [h_rhs]
  have hmain :
      (F_cl_in r 0 - F_cl_out r y) * (4 * (1 + z) ^ 6 * (1 + u) ^ 12) * 1024000000000000000000000000 =
      ((((8000000 * ((2 * H_cl 0 r - (1 + r) ^ 2 * (1 - r)) * (1 + u) ^ 3)) ^ 2 +
         (8000000 * ((2 * H_cl (-r) 0 - (1 + r) ^ 2 * (1 - r)) * (1 + u) ^ 3)) ^ 2) *
          (200 * (1 + u)) ^ 6 * (1 + z) ^ 6) -
       ((64000000000000 * ((2 * H_cl r y - (1 + r) ^ 2 * (1 - r) * h_cl y) * ((1 + z) ^ 3 * (1 + u) ^ 6))) ^ 2 +
        (64000000000000 * ((2 * H_cl (-r) y - (1 + r) ^ 2 * (1 - r) * h_cl y) * ((1 + z) ^ 3 * (1 + u) ^ 6))) ^ 2)) / 8 := by
    rw [hF0, hFy]; ring
  rw [hmain, hk0, hk0n, hkout, hkneg]
  apply mul_right_cancel₀ (by norm_num : (8 : ℝ) ≠ 0)
  rw [div_mul_cancel₀ _ (by norm_num)]
  unfold cert_B_cl_int
  ring

private lemma cl_outer_aux (r y : ℝ)
    (hr0 : 0 ≤ r) (hrR : r < 39 / 200) (hry : r ≤ y) (hy1 : y ≤ 1) :
    F_cl_out r y ≤ F_cl_in r 0 := by
  have hu_pos : (39 : ℝ) / 200 - r > 0 := by linarith
  set u := r / ((39 : ℝ) / 200 - r)
  have hu0 : 0 ≤ u := div_nonneg hr0 hu_pos.le
  have hu1 : 1 + u > 0 := by linarith
  have hr_eq : r = ((39 : ℝ) / 200) * u / (1 + u) :=
    mobius_r_eq ((39 : ℝ) / 200) r u hu_pos.ne' (by linarith) rfl
  by_cases hy_eq : y = 1
  · subst hy_eq
    have h1 : K_cl_out r 1 = 0 := by unfold K_cl_out h_cl H_cl; ring
    have h2 : K_cl_neg r 1 = 0 := by unfold K_cl_neg h_cl H_cl; ring
    have hfout : F_cl_out r 1 = 0 := by unfold F_cl_out; rw [h1, h2]; ring
    rw [hfout]
    unfold F_cl_in
    positivity
  · have hy_lt : y < 1 := lt_of_le_of_ne hy1 hy_eq
    have hz_pos : 1 - y > 0 := by linarith
    set z := (y - r) / (1 - y)
    have hz0 : 0 ≤ z := div_nonneg (by linarith) hz_pos.le
    have hz1 : 1 + z > 0 := by linarith
    have hy_eq_z : y = (r + z) / (1 + z) :=
      mobius_y_out_eq r y z hz_pos.ne' hz1.ne' rfl
    have hid := cert_B_cl_identity z u hz0 hu0
    dsimp only at hid
    rw [← hr_eq, ← hy_eq_z] at hid
    have hnn : 0 ≤ cert_B_cl z u := cert_B_cl_nonneg z u hz0 hu0
    have hden_pos : 0 < 4 * (1 + z) ^ 6 * (1 + u) ^ 12 := by positivity
    have hdiff : 0 ≤ F_cl_in r 0 - F_cl_out r y := by
      have hprod : 0 ≤ (F_cl_in r 0 - F_cl_out r y) * (4 * (1 + z) ^ 6 * (1 + u) ^ 12) := by
        rw [hid]; exact hnn
      have h1 : 0 ≤ (F_cl_in r 0 - F_cl_out r y) * (4 * (1 + z) ^ 6 * (1 + u) ^ 12) /
          (4 * (1 + z) ^ 6 * (1 + u) ^ 12) := div_nonneg hprod hden_pos.le
      rwa [mul_div_cancel_right₀ _ hden_pos.ne'] at h1
    linarith

theorem beam_global_positivity_clamped (r y : ℝ)
    (hr0 : 0 ≤ r) (hrR : r ≤ 39 / 200) (hP : P_cl r ≤ 0)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (y ≤ r → F_cl_in r y ≤ F_cl_in r 0) ∧
    (r ≤ y → F_cl_out r y ≤ F_cl_in r 0) := by
  have hr_ne : r ≠ 39 / 200 := by
    intro h; rw [h] at hP; unfold P_cl at hP; norm_num at hP
  have hr_lt : r < 39 / 200 := lt_of_le_of_ne hrR hr_ne
  refine ⟨?_, ?_⟩
  · intro hyr
    by_cases hy_eq : y = r
    · subst hy_eq
      have hsame : F_cl_in y y = F_cl_out y y := by
        unfold F_cl_in F_cl_out K_cl_in K_cl_out; ring
      rw [hsame]
      exact cl_outer_aux y y hr0 hr_lt le_rfl hy1
    · have hy_lt : y < r := lt_of_le_of_ne hyr hy_eq
      have hu_pos : (39 : ℝ) / 200 - r > 0 := by linarith
      set u := r / ((39 : ℝ) / 200 - r)
      have hu0 : 0 ≤ u := div_nonneg hr0 hu_pos.le
      have hu1 : 1 + u > 0 := by linarith
      have hr_eq : r = ((39 : ℝ) / 200) * u / (1 + u) :=
        mobius_r_eq ((39 : ℝ) / 200) r u hu_pos.ne' hu1.ne' rfl
      have hz_pos : r - y > 0 := by linarith
      set z := y / (r - y)
      have hz0 : 0 ≤ z := div_nonneg hy0 hz_pos.le
      have hz1 : 1 + z > 0 := by linarith
      have hy_eq_z : y = r * z / (1 + z) :=
        mobius_r_eq r y z hz_pos.ne' hz1.ne' rfl
      have hidJ := cert_J_cl_identity z u hz0 hu0
      dsimp only at hidJ
      rw [← hr_eq, ← hy_eq_z] at hidJ
      have hJnn : 0 ≤ cert_J_cl z u := cert_J_cl_nonneg z u hz0 hu0
      have hdenJ : 0 < 4 * (1 + z) ^ 3 * (1 + u) ^ 9 := by positivity
      have hJ : 0 ≤ J_cl r y := by
        have hprod : 0 ≤ J_cl r y * (4 * (1 + z) ^ 3 * (1 + u) ^ 9) := by
          rw [hidJ]; exact hJnn
        have h1 : 0 ≤ J_cl r y * (4 * (1 + z) ^ 3 * (1 + u) ^ 9) /
            (4 * (1 + z) ^ 3 * (1 + u) ^ 9) := div_nonneg hprod hdenJ.le
        rwa [mul_div_cancel_right₀ _ hdenJ.ne'] at h1
      have hr1 : r ≠ 1 := by linarith
      have hr2 : 2 * r + 1 ≠ 0 := by linarith
      have hr3 : 1 - 5 * r ^ 2 ≠ 0 := by nlinarith
      have hstat := (clamped_stationary_and_split_poly r y hr1 hr2 hr3).2.2
      have hterm1 : 0 ≤ (-(3 : ℝ) / 2 * (1 - r) ^ 2 * P_cl r) * y ^ 2 := by
        have hP_neg : 0 ≤ -P_cl r := by linarith
        have h1r2 : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
        have hy2 : 0 ≤ y ^ 2 := sq_nonneg _
        have : -(3 : ℝ) / 2 * (1 - r) ^ 2 * P_cl r = (3 / 2) * (1 - r) ^ 2 * (-P_cl r) := by ring
        rw [this]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1r2) hP_neg) hy2
      have hterm2 : 0 ≤ y ^ 3 * J_cl r y := mul_nonneg (pow_nonneg hy0 3) hJ
      linarith
  · intro hry
    exact cl_outer_aux r y hr0 hr_lt hry hy1

end BeamMinimax
