module

public import Proofs.Measure.MeasureFilterNnrealDefs
public import Proofs.Measure.MeasurePolyPrime2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → aux_sym_6424 M} {n n' : ℝ} {w w' : aux_sym_3096 p M}

structure AuxNs3321 (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (n : ℝ) : Prop where
  aux_sym_2786 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → aux_sym_6440.aux_sym_9799 (z a) (z b)
  norm : ∀ a ∈ N, aux_sym_2804 (z a) = n
omit [Infinite K] in
theorem AuxNs3321.mono (h : AuxNs3321 N z n) (hT : T ⊆ N) : AuxNs3321 T z n :=
  ⟨fun a ha b hb => h.aux_sym_2786 a (hT ha) b (hT hb), fun a ha => h.norm a (hT ha)⟩

theorem AuxNs3321.aux_le_lem_8581 (h : AuxNs3321 N z n) (h2 : 2 ≤ N.card) : aux_sym_2804 (aux_sym_48 p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, ha, hb]
  set u : OnePoint K → aux_sym_6424 M := fun v => if v ∈ ({a, b} : Finset (OnePoint K)) then z v else 0 with hu
  have zero : aux_sym_10283 p N u a = 0 := by
    rw [eq_of_finset_lem_73 p u a sub fun v _ aux_sym_6589 => ite_eq_right aux_sym_6589, aux_eq_lem_6162 p u a hab]
    simpa [hu, aux_sym_6440.aux_sym_9799] using h.aux_sym_2786 a ha b hb hab
  have aux_sym_10973 := dist_sum_le_lem_6 p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at aux_sym_10973
  have h₁ : ∑ v ∈ N \ {a, b}, dist (z v) (u v) = (N.card - 2) * n := by
    rw [Finset.sum_congr rfl (g := fun _ => n) fun v aux_sym_6589 => ?_, Finset.sum_const, Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab, nsmul_eq_mul, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at aux_sym_6589
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right aux_sym_6589.2)).trans (h.norm v aux_sym_6589.1)
  have h₂ : ∑ v ∈ ({a, b} : Finset (OnePoint K)), dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v aux_sym_6589 => dist_eq_zero.2 (ite_eq_left aux_sym_6589).symm
  rw [aux_eq_lem_12179 p N z a]
  change dist _ _ ≤ _
  linarith

theorem aux_le_lem_9754 {a b : OnePoint K} (hab : a ≠ b) {x y : aux_sym_6424 M} (h : aux_sym_6440.aux_sym_9799 x y) {ξ : aux_sym_3096 p M}
    (hξ : ξ.AuxNs1207) : AuxNs4528.aux_sym_281 a x ξ + AuxNs4528.aux_sym_281 b y ξ ≤ ξ.aux_sym_92 := by
  have h₁ := aux_sym_1955 p hab x y hξ
  have h₀ : AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) (0 : aux_sym_6424 M) = 0 := by
    simpa using AuxNs4528.eq_of_nnreal_lem_331 (Λ := AuxNs1460.aux_decl_111 K p) (0 : aux_sym_6424 M) 0
  rw [show x ⊞₂ y = 0 from h, h₀, aux_eq_zero_lem_235] at h₁
  linarith

theorem aux_le_lem_1934 (s : OnePoint K) (x : aux_sym_6424 M) (ξ : aux_sym_3096 p M) : AuxNs4528.aux_sym_281 s x ξ ≤ aux_sym_2804 x * aux_sym_2804 ξ :=
  (AuxNs4528.aux_le_lem_9326 ξ s x).trans ((le_abs_self _).trans (AuxNs4528.aux_eq_lem_8989 ξ s ▸ aux_le_lem_2748 _ _))

theorem aux_eq_lem_8576 (a : ℝ≥0) (ξ : aux_sym_3096 p M) : AuxNs4528.aux_sym_92 (a • ξ) = a * ξ.aux_sym_92 := by
  rw [AuxNs4528.aux_sym_92, AuxNs4528.aux_eq_lem_6298, ENNReal.toReal_mul, ENNReal.coe_toReal, AuxNs4528.aux_sym_92]

structure aux_sym_5497 (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (n : ℝ) (w : aux_sym_3096 p M) : Prop where
  fin : w.AuxNs1207
  norm : aux_sym_2804 w = n
  con : ∀ v ∈ N, AuxNs4528.aux_sym_281 v (z v) w = n ^ 2
  dg : w.aux_sym_92 = 2 * n ^ 2
theorem aux_sym_5497.mono (h : aux_sym_5497 N z n w) (hT : T ⊆ N) : aux_sym_5497 T z n w :=
  ⟨h.fin, h.norm, fun v aux_sym_6589 => h.con v (hT aux_sym_6589), h.dg⟩
theorem aux_sym_5497.aux_sym_377 (h : aux_sym_5497 N z n w) : AuxNs4528.AuxNs6552 N z w = (N.card - 2) * n ^ 2 := by
  rw [AuxNs4528.AuxNs6552, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring
theorem aux_sym_5497.aux_sym_347 (h : aux_sym_5497 N z n w) {v} (aux_sym_6589 : v ∈ N) (hn : aux_sym_2804 (z v) = n) : w.aux_sym_347 v = z v := by
  have h₁ := AuxNs4528.aux_le_lem_9326 w v (z v)
  have h₂ := dist_lem (z v) (w.aux_sym_347 v)
  rw [h.con v aux_sym_6589] at h₁
  rw [AuxNs4528.aux_eq_lem_8989, hn, h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := z v) (y := w.aux_sym_347 v)])).symm

private theorem AuxNs3321.aux_sym_9200 (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card) (hS : aux_sym_2804 (aux_sym_48 p N z) = (N.card - 2) * n)
    {v} (aux_sym_6589 : v ∈ N) : AuxNs4528.aux_sym_281 v (z v) (aux_sym_48 p N z) = n * aux_sym_2804 (aux_sym_48 p N z) := by
  classical
  have H := aux_lem_17755 p N z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem aux_sym_6589]; omega)
  have haN := Finset.mem_of_mem_erase ha
  have h_step_20824 := Finset.mem_of_mem_erase hb
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, haN, h_step_20824]
  have le : ∀ u ∈ N \ {a, b}, AuxNs4528.aux_sym_281 u (z u) (aux_sym_48 p N z) ≤ n * aux_sym_2804 (aux_sym_48 p N z) := fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ aux_le_lem_1934 u (z u) _
  have pair := aux_le_lem_9754 hab (h.aux_sym_2786 a haN b h_step_20824 hab) H.fin
  have eq := H.eq
  rw [AuxNs4528.AuxNs6552, ← Finset.sum_sdiff sub, Finset.sum_pair hab] at eq
  have card : ((N \ {a, b}).card : ℝ) = N.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_pair hab, Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const, nsmul_eq_mul, card, ← mul_assoc, ← hS]
    nlinarith
  · simp [aux_sym_6589, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm]

theorem AuxNs3321.aux_exists_lem_401 (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ aux_sym_2804 (aux_sym_48 p N z)) :
    ∃ w : aux_sym_3096 p M, aux_sym_5497 N z n w := by
  have H := aux_lem_17755 p N z
  have aux_sym_5370 := le_antisymm (h.aux_le_lem_8581 (p := p) (by omega)) hS
  have pos : (0 : ℝ) < N.card - 2 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    linarith
  have con := fun v aux_sym_6589 => h.aux_sym_9200 h3 aux_sym_5370 (v := v) aux_sym_6589
  have dg : (aux_sym_48 p N z).aux_sym_92 = 2 * n * aux_sym_2804 (aux_sym_48 p N z) := by
    have eq := H.eq
    rw [AuxNs4528.AuxNs6552, Finset.sum_congr rfl con, Finset.sum_const, nsmul_eq_mul, aux_sym_5370] at eq
    rw [aux_sym_5370]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ((N.card : ℝ) - 2)⁻¹ := ⟨⟨_, inv_nonneg.2 pos.le⟩, rfl⟩
  refine ⟨c • aux_sym_48 p N z, H.fin.smul c, ?_, fun v aux_sym_6589 => ?_, ?_⟩
  · rw [aux_eq_lem_14871, aux_sym_5370, hc]; field_simp
  · rw [AuxNs4528.eq_of_nnreal_lem_86, con v aux_sym_6589, aux_sym_5370, hc]; field_simp
  · rw [aux_eq_lem_8576, dg, aux_sym_5370, hc]; field_simp

theorem le_of_nnreal_lem_112 {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) (c : ℝ≥0) {r : ℝ} (h₁ : aux_sym_2804 ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ AuxNs4528.AuxNs6552 N z ξ) : c ^ 2 * r ≤ aux_sym_2804 (aux_sym_48 p N z) ^ 2 := by
  have h := (aux_lem_17755 p N z).aux_sym_9212 (hξ.smul c)
  rw [AuxNs4528.eq_of_nnreal_lem_238, aux_eq_lem_14871] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ)),
    sq_nonneg (dist (c • ξ) (aux_sym_48 p N z))]

theorem aux_sym_5497.card_eq_lem_92 (hw : aux_sym_5497 N z n w) (h : AuxNs3321 N z n) (h2 : 2 ≤ N.card) :
    aux_sym_48 p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat]
  refine ((aux_lem_17755 p N z).aux_eq_lem_154 (hw.fin.smul _) ?_).symm
  rw [AuxNs4528.eq_of_nnreal_lem_238, aux_eq_lem_14871, hc, hw.aux_sym_377, hw.norm]
  nlinarith [h.aux_le_lem_8581 (p := p) h2, aux_sym_6881 (aux_sym_48 p N z)]

theorem aux_sym_5497.aux_sym_7026 (hw : aux_sym_5497 N z n w) {v} (aux_sym_6589 : v ∈ N) (hn : aux_sym_2804 (z v) = n) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : aux_sym_3096 p M) : (1 - θ) * aux_sym_6129 w η ≤ AuxNs4528.aux_sym_281 v (z v) η - AuxNs4528.aux_sym_281 v (θ • z v) η := by
  have h_step_23956 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (θ • z v) (z v) = (1 - θ) * n := by
    have := dist_nnreal_fld θ 1 (z v)
    rwa [one_smul, NNReal.coe_one, abs_sub_comm, abs_of_nonneg (by linarith), ← aux_sym_2804, hn] at this
  have h₁ := aux_le_lem_1934 v (θ • z v) w
  rw [aux_eq_lem_14871, hn, hw.norm] at h₁
  have h₂ := AuxNs4528.aux_le_lem_8048 w η v (θ • z v) (z v) (by rw [hd, hw.norm, hw.con v aux_sym_6589]; linarith)
  rw [hd, hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0

theorem aux_sym_5497.card_le_of_nnreal_lem_10 (hw : aux_sym_5497 N z n w) (h : AuxNs3321 N z n) (h2 : 2 ≤ N.card) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) {η : aux_sym_3096 p M} (hη : η.AuxNs1207) :
    AuxNs4528.AuxNs6552 N (fun v => θ • z v) η ≤ (N.card * θ - 2) * aux_sym_6129 w η := by
  have h₁ := (aux_lem_17755 p N z).le η hη
  rw [hw.card_eq_lem_92 h h2, eq_of_nnreal_lem_359, NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat, aux_sym_876] at h₁
  have h₂ := Finset.sum_le_sum fun v aux_sym_6589 => hw.aux_sym_7026 aux_sym_6589 (h.norm v aux_sym_6589) h0 hθ η
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h₂
  rw [AuxNs4528.AuxNs6552] at h₁ ⊢
  linarith

theorem AuxNs3321.eq_zero_of_nnreal_card_lem (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ aux_sym_2804 (aux_sym_48 p N z))
    {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) : aux_sym_2804 (aux_sym_48 p N fun v => θ • z v) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ aux_sym_6881 (z a) : 0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (aux_sym_6881 _)
    rw [aux_eq_lem_12179 p N _ a]
    refine (sum_le_lem_265 p N _ a).trans (Finset.sum_eq_zero fun v aux_sym_6589 => ?_).le
    rw [aux_eq_lem_14871, h.norm v aux_sym_6589, ← h0, mul_zero]
  obtain ⟨w, hw⟩ := h.aux_exists_lem_401 h3 hS
  have h_step_37396 : θ ≤ 1 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    have : (θ : ℝ) ≤ 1 := by nlinarith [θ.2]
    exact_mod_cast this
  have H := aux_lem_17755 p N fun v => θ • z v
  have h₁ := hw.card_le_of_nnreal_lem_10 h (by omega) h0 h_step_37396 H.fin
  rw [H.eq, hθ, sub_self, zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))

theorem aux_sym_5497.le_of_card_sum_lem_2 (hw : aux_sym_5497 N z n w) (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card) {y : aux_sym_6424 M}
    (hy : 0 ≤ ∑ v ∈ N, aux_sym_6129 (z v) y) : 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ y) w := by
  have h₁ := (aux_lem_17755 p N z).le (AuxNs4528.aux_sym_2745 _ y) (by rw [AuxNs4528.AuxNs1207, AuxNs4528.aux_eq_zero_lem_167]; exact ENNReal.zero_ne_top)
  rw [AuxNs4528.sum_eq_lem_863, hw.card_eq_lem_92 h (by omega), eq_of_nnreal_lem_359] at h₁
  have pos : (0 : ℝ) < ((N.card - 2 : ℕ) : ℝ≥0) := by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos

private theorem aux_sym_5497.card_le_lem_103 (hw : aux_sym_5497 N z n w) (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, aux_sym_6129 (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ AuxNs4528.AuxNs6552 N (fun v => z v ⊞₂ z' v) w := by
  rw [← hw.aux_sym_377, AuxNs4528.AuxNs6552, AuxNs4528.AuxNs6552]
  refine sub_le_sub_right (Finset.sum_le_sum fun v aux_sym_6589 => ?_) _
  have h₁ := hw.le_of_card_sum_lem_2 h h3 (y := z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v aux_sym_6589).ge
  linarith [AuxNs4528.aux_le_lem_10053 w v (z v) (z' v)]

theorem aux_sym_5497.card_le_lem_305 (hw : aux_sym_5497 N z n w) (hw' : aux_sym_5497 N z' n' w') (h : AuxNs3321 N z n) (h' : AuxNs3321 N z' n')
    (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, aux_sym_6129 (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ aux_sym_2804 (aux_sym_48 p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [← hc]
  refine le_of_nnreal_lem_112 (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁ := AuxNs4528.aux_le_lem_412 w w' a
    rw [hw.aux_sym_347 ha (h.norm a ha), hw'.aux_sym_347 ha (h'.norm a ha), h0 a ha a ha] at h₁
    rw [aux_eq_lem_15214, hw.norm, hw'.norm]
    linarith
  · have h₁ := hw.card_le_lem_103 h h3 h0
    have h₂ := hw'.card_le_lem_103 h' h3 fun a ha b hb => (aux_sym_876 _ _).trans (h0 b hb a ha)
    simp only [aux_sym_7494 (z' _)] at h₂
    rw [hc]
    linarith [AuxNs4528.aux_le_lem_7187 N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin]

end aux_sym_4249.aux_sym_1256
