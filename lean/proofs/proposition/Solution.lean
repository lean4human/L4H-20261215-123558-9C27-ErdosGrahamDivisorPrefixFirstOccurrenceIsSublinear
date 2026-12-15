import Target

theorem e468_sq (Y : ℕ) : ∑ g ∈ Finset.Icc 1 Y, ((g : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (Y + 1)
  have e : Finset.Ioo 0 (Y + 1) = Finset.Icc 1 Y := by
    ext x
    simp only [Finset.mem_Ioo, Finset.mem_Icc]
    omega
  rw [e] at h
  simpa using h

theorem e468_tail (Y b : ℕ) (hb : 1 ≤ b) :
    ∑ a ∈ (Finset.Icc 1 Y).filter (fun a => b ≤ a), ((a : ℝ) ^ 2)⁻¹ ≤ 2 / b := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) (b - 1) (Y + 1)
  have e : Finset.Ioo (b - 1) (Y + 1) = (Finset.Icc 1 Y).filter (fun a => b ≤ a) := by
    ext x
    simp only [Finset.mem_Ioo, Finset.mem_Icc, Finset.mem_filter]
    omega
  have e2 : ((b - 1 : ℕ) : ℝ) + 1 = b := by exact_mod_cast Nat.sub_add_cancel hb
  rw [e, e2] at h
  exact h

theorem e468_double (Y : ℕ) :
    ∑ a ∈ Finset.Icc 1 Y, ∑ b ∈ Finset.Icc 1 Y,
      (if b ≤ a then ((a : ℝ) ^ 2)⁻¹ * (b : ℝ)⁻¹ else 0) ≤ 4 := by
  rw [Finset.sum_comm]
  calc ∑ b ∈ Finset.Icc 1 Y, ∑ a ∈ Finset.Icc 1 Y,
        (if b ≤ a then ((a : ℝ) ^ 2)⁻¹ * (b : ℝ)⁻¹ else 0)
      ≤ ∑ b ∈ Finset.Icc 1 Y, 2 * ((b : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.1 hb).1
        have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        calc (∑ a ∈ (Finset.Icc 1 Y).filter (fun a => b ≤ a), ((a : ℝ) ^ 2)⁻¹) * (b : ℝ)⁻¹
            ≤ (2 / b) * (b : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (e468_tail Y b hb1) (by positivity)
          _ = 2 * ((b : ℝ) ^ 2)⁻¹ := by field_simp
    _ = 2 * ∑ b ∈ Finset.Icc 1 Y, ((b : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 4 := by linarith [e468_sq Y]

def e468J (Y : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).filter
    (fun p => p.2.2.1 ≤ p.2.1 ∧ p.1 * p.2.1 * p.2.2.1 * p.2.2.2 ≤ Y)

theorem e468_inner (Y g a b : ℕ) (hg : 1 ≤ g) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ m ∈ Finset.Icc 1 Y,
      (if b ≤ a ∧ g * a * b * m ≤ Y then 1 / ((g : ℝ) * a) else 0)
    ≤ (Y : ℝ) * ((g : ℝ) ^ 2)⁻¹ * (if b ≤ a then ((a : ℝ) ^ 2)⁻¹ * (b : ℝ)⁻¹ else 0) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases hba : b ≤ a
  · simp only [hba, true_and, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hpos : 0 < g * a * b := Nat.mul_pos (Nat.mul_pos hg ha) hb
    have hcard : ((Finset.Icc 1 Y).filter (fun m => g * a * b * m ≤ Y)).card
        ≤ Y / (g * a * b) := by
      calc _ ≤ (Finset.Icc 1 (Y / (g * a * b))).card := by
            apply Finset.card_le_card
            intro m hm
            rw [Finset.mem_filter, Finset.mem_Icc] at hm
            rw [Finset.mem_Icc]
            exact ⟨hm.1.1, (Nat.le_div_iff_mul_le hpos).2 (by rw [mul_comm]; exact hm.2)⟩
        _ = Y / (g * a * b) := by simp
    have hcard2 : (((Finset.Icc 1 Y).filter (fun m => g * a * b * m ≤ Y)).card : ℝ)
        ≤ (Y : ℝ) / ((g : ℝ) * a * b) := by
      calc _ ≤ ((Y / (g * a * b) : ℕ) : ℝ) := by exact_mod_cast hcard
        _ ≤ (Y : ℝ) / ((g * a * b : ℕ) : ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; ring
    calc _ ≤ (Y : ℝ) / ((g : ℝ) * a * b) * (1 / ((g : ℝ) * a)) :=
          mul_le_mul_of_nonneg_right hcard2 (by positivity)
      _ = _ := by field_simp
  · simp [hba]

theorem e468_J (Y : ℕ) : ∑ p ∈ e468J Y, 1 / ((p.1 : ℝ) * p.2.1) ≤ 8 * Y := by
  unfold e468J
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_product]
  calc _ ≤ ∑ g ∈ Finset.Icc 1 Y, ∑ a ∈ Finset.Icc 1 Y, ∑ b ∈ Finset.Icc 1 Y,
        (Y : ℝ) * ((g : ℝ) ^ 2)⁻¹ * (if b ≤ a then ((a : ℝ) ^ 2)⁻¹ * (b : ℝ)⁻¹ else 0) := by
        apply Finset.sum_le_sum
        intro g hg
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        exact e468_inner Y g a b (Finset.mem_Icc.1 hg).1 (Finset.mem_Icc.1 ha).1
          (Finset.mem_Icc.1 hb).1
    _ = (Y : ℝ) * (∑ g ∈ Finset.Icc 1 Y, ((g : ℝ) ^ 2)⁻¹) *
        ∑ a ∈ Finset.Icc 1 Y, ∑ b ∈ Finset.Icc 1 Y,
          (if b ≤ a then ((a : ℝ) ^ 2)⁻¹ * (b : ℝ)⁻¹ else 0) := by
        simp only [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (Y : ℝ) * 2 * 4 := by
        apply mul_le_mul _ (e468_double Y) _ (by positivity)
        · exact mul_le_mul_of_nonneg_left (e468_sq Y) (by positivity)
        · apply Finset.sum_nonneg
          intro a _
          apply Finset.sum_nonneg
          intro b _
          split_ifs <;> positivity
    _ = 8 * Y := by ring

def e468Pairs (Y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).filter
    (fun p => p.2 ∣ p.1 ∧ 4 * p.1 ≤ erdos468PrefixSum p.1 p.2)

def e468D (p : ℕ × ℕ) : Finset ℕ := p.1.divisors.filter (fun d => 1 < d ∧ d ≤ p.2)

def e468psi (p : ℕ × ℕ × ℕ × ℕ) : (_ : ℕ × ℕ) × ℕ :=
  ⟨(p.1 * p.2.1 * p.2.2.1 * p.2.2.2, p.2.2.2 * p.2.1), p.2.2.2 * p.2.2.1⟩

theorem e468_param {n t d : ℕ} (hn : 0 < n) (ht : t ∣ n) (hd : d ∣ n) :
    ∃ g a b m : ℕ, n = g * a * b * m ∧ t = m * a ∧ d = m * b := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hm : 0 < Nat.gcd t d := Nat.gcd_pos_of_pos_right t hd0
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left t d
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right t d
  have hl : Nat.lcm t d ∣ n := Nat.lcm_dvd ht hd
  obtain ⟨g, hg⟩ := hl
  have h1 : Nat.gcd t d * Nat.lcm t d = t * d := Nat.gcd_mul_lcm t d
  have h2 : Nat.lcm t d = Nat.gcd t d * a * b := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [h1]
    calc t * d = (Nat.gcd t d * a) * (Nat.gcd t d * b) := by rw [← ha, ← hb]
      _ = _ := by ring
  refine ⟨g, a, b, Nat.gcd t d, ?_, ha, hb⟩
  rw [hg, h2]
  ring

theorem e468_cover (Y : ℕ) :
    (e468Pairs Y).sigma e468D ⊆ (e468J Y).image e468psi := by
  rintro ⟨⟨n, t⟩, d⟩ h
  simp only [Finset.mem_sigma, e468Pairs, e468D, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Nat.mem_divisors] at h
  obtain ⟨⟨⟨⟨hn1, hnY⟩, _, _⟩, htn, _⟩, ⟨hdn, _⟩, _, hdt⟩ := h
  obtain ⟨g, a, b, m, rfl, rfl, rfl⟩ := e468_param (by omega) htn hdn
  have hne : g * a * b * m ≠ 0 := by omega
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
  have hg : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
  have hn0 : 0 < g * a * b * m := by omega
  rw [Finset.mem_image]
  refine ⟨(g, a, b, m), ?_, rfl⟩
  simp only [e468J, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have k1 : g ≤ g * a * b * m := Nat.le_of_dvd hn0 ⟨a * b * m, by ring⟩
  have k2 : a ≤ g * a * b * m := Nat.le_of_dvd hn0 ⟨g * b * m, by ring⟩
  have k3 : b ≤ g * a * b * m := Nat.le_of_dvd hn0 ⟨g * a * m, by ring⟩
  have k4 : m ≤ g * a * b * m := Nat.le_of_dvd hn0 ⟨g * a * b, by ring⟩
  exact ⟨⟨⟨hg, k1.trans hnY⟩, ⟨ha, k2.trans hnY⟩, ⟨hb, k3.trans hnY⟩, ⟨hm, k4.trans hnY⟩⟩,
    Nat.le_of_mul_le_mul_left hdt hm, hnY⟩

theorem e468_pairs_card (Y : ℕ) : ((e468Pairs Y).card : ℝ) ≤ 2 * Y := by
  have h1 : ((e468Pairs Y).card : ℝ) ≤
      ∑ p ∈ e468Pairs Y, (1 / 4 : ℝ) * ∑ d ∈ e468D p, (d : ℝ) / p.1 := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    apply Finset.sum_le_sum
    intro p hp
    simp only [e468Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hp0 : (0 : ℝ) < p.1 := by exact_mod_cast hp.1.1.1
    have hs : (4 : ℝ) * p.1 ≤ ∑ d ∈ e468D p, (d : ℝ) := by
      have h0 : 4 * p.1 ≤ ∑ d ∈ e468D p, d := hp.2.2
      have h1 : ((4 * p.1 : ℕ) : ℝ) ≤ ((∑ d ∈ e468D p, d : ℕ) : ℝ) := Nat.cast_le.2 h0
      rw [Nat.cast_sum, Nat.cast_mul] at h1
      exact h1
    rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hp0]
    linarith
  have h2 : ∑ p ∈ e468Pairs Y, ∑ d ∈ e468D p, (d : ℝ) / p.1 ≤ 8 * Y := by
    rw [Finset.sum_sigma']
    calc _ ≤ ∑ x ∈ (e468J Y).image e468psi, (x.2 : ℝ) / x.1.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (e468_cover Y)
            (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ e468J Y, ((e468psi p).2 : ℝ) / (e468psi p).1.1 :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∑ p ∈ e468J Y, 1 / ((p.1 : ℝ) * p.2.1) := by
          apply Finset.sum_congr rfl
          rintro ⟨g, a, b, m⟩ hp
          simp only [e468J, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          obtain ⟨⟨⟨hg, _⟩, ⟨ha, _⟩, ⟨hb, _⟩, hm, _⟩, _⟩ := hp
          have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
          have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
          have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
          simp only [e468psi]
          push_cast
          field_simp
      _ ≤ 8 * Y := e468_J Y
  rw [← Finset.mul_sum] at h1
  linarith

theorem e468_count (X : ℕ) (W : Finset ℕ) (hW : W ⊆ Finset.Icc 1 X)
    (hw : ∀ N ∈ W, erdos468SmallWitness N (1 / 4)) : W.card ≤ 2 * (X / 4) := by
  have hsub : W ⊆ (e468Pairs (X / 4)).image (fun p => erdos468PrefixSum p.1 p.2) := by
    intro N hN
    have hNX := Finset.mem_Icc.1 (hW hN)
    obtain ⟨n, t, hn, ht, ht1, hP, hle⟩ := hw N hN
    have h4 : 4 * n ≤ N := by
      have : (4 : ℝ) * n ≤ N := by linarith
      exact_mod_cast this
    have htn := Nat.dvd_of_mem_divisors ht
    have htle := Nat.le_of_dvd (by omega) htn
    rw [Finset.mem_image]
    refine ⟨(n, t), ?_, hP⟩
    simp only [e468Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, htn, ?_⟩
    rw [hP]
    exact h4
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := e468_pairs_card (X / 4)
  have h3 : (e468Pairs (X / 4)).card ≤ 2 * (X / 4) := by exact_mod_cast h2
  exact h1.trans h3

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨N₀, hN₀, hall⟩ := h (1 / 4) (by norm_num)
  have h1 := e468_count (2 * N₀) (Finset.Icc N₀ (2 * N₀))
    (Finset.Icc_subset_Icc (by omega) le_rfl)
    (fun N hN => hall N (Finset.mem_Icc.1 hN).1)
  rw [Nat.card_Icc] at h1
  omega
