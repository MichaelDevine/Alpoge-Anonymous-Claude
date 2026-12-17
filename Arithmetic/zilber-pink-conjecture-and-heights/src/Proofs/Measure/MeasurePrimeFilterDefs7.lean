module

public import Proofs.Measure.MeasureFilterNnrealDefs2
public import Proofs.Measure.MeasurePolyPrime4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → aux_sym_6424 M} {n n' : ℝ} {w w' : aux_sym_3096 p M}

structure AuxNs3321 (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (n : ℝ) : Prop where
  aux_sym_2786 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → aux_sym_6440.aux_sym_9799 (z a) (z b)
  norm : ∀ a ∈ N, aux_sym_2804 (z a) = n
omit [Infinite K] in
theorem AuxNs3321.mono (h : AuxNs3321 N z n) (hT : T ⊆ N) : AuxNs3321 T z n :=
  ⟨fun a ha b hb hab => h.aux_sym_2786 a (hT ha) b (hT hb) hab, fun a ha => h.norm a (hT ha)⟩

omit [Infinite K] in
private theorem aux_sym_5535 (h : AuxNs3321 N z n) (hN : N.Nonempty) : 0 ≤ n := by
  obtain ⟨a, ha⟩ := hN
  exact h.norm a ha ▸ aux_sym_6881 _

private theorem sum_eq_lem_50 (ξ : aux_sym_3096 p M) : AuxNs4528.AuxNs6552 N z ξ = ∑ v ∈ N, AuxNs4528.aux_sym_281 v (z v) ξ - ξ.aux_sym_92 := rfl

theorem aux_le_lem_9754 {a b : OnePoint K} (hab : a ≠ b) {x y : aux_sym_6424 M} (h : aux_sym_6440.aux_sym_9799 x y)
    {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) : AuxNs4528.aux_sym_281 a x ξ + AuxNs4528.aux_sym_281 b y ξ ≤ ξ.aux_sym_92 := by
  have key := aux_sym_1955 p hab x y hξ
  have h0 : AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) (0 : aux_sym_6424 M) = 0 := by
    rw [← aux_iff_lem_479, ← AuxNs4528.aux_eq_lem_8989 _ OnePoint.infty, AuxNs4528.aux_eq_lem_12057, aux_eq_zero_lem_2150]
  rw [show x ⊞₂ y = 0 from h, h0, aux_eq_zero_lem_235] at key
  linarith

theorem aux_le_lem_1934 (s : OnePoint K) (x : aux_sym_6424 M) (ξ : aux_sym_3096 p M) : AuxNs4528.aux_sym_281 s x ξ ≤ aux_sym_2804 x * aux_sym_2804 ξ :=
  (AuxNs4528.aux_le_lem_9326 ξ s x).trans <| (le_abs_self _).trans <|
    (aux_le_lem_2748 x (ξ.aux_sym_347 s)).trans_eq (by rw [AuxNs4528.aux_eq_lem_8989])

theorem aux_eq_lem_8576 (a : ℝ≥0) (ξ : aux_sym_3096 p M) : AuxNs4528.aux_sym_92 (a • ξ) = a * ξ.aux_sym_92 := by
  unfold AuxNs4528.aux_sym_92
  rw [AuxNs4528.aux_eq_lem_6298, ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem AuxNs3321.aux_le_lem_1022 (h : AuxNs3321 N z n) {v} (aux_sym_6589 : v ∈ N) (ξ : aux_sym_3096 p M) :
    AuxNs4528.aux_sym_281 v (z v) ξ ≤ n * aux_sym_2804 ξ := h.norm v aux_sym_6589 ▸ aux_le_lem_1934 v (z v) ξ

open Classical in
private theorem AuxNs3321.aux_lem_504 (h : AuxNs3321 N z n) {a b} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    aux_sym_2804 (aux_sym_48 p N z) ^ 2 + ∑ v ∈ (N.erase a).erase b, (n * aux_sym_2804 (aux_sym_48 p N z) -
      AuxNs4528.aux_sym_281 v (z v) (aux_sym_48 p N z)) ≤ (N.card - 2) * n * aux_sym_2804 (aux_sym_48 p N z) ∧
    ∀ v ∈ (N.erase a).erase b, 0 ≤ n * aux_sym_2804 (aux_sym_48 p N z) - AuxNs4528.aux_sym_281 v (z v) (aux_sym_48 p N z) := by
  have H := aux_lem_17755 p N z
  have hb' : b ∈ N.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := Finset.add_sum_erase N (fun v => AuxNs4528.aux_sym_281 v (z v) (aux_sym_48 p N z)) ha
  have h2 := Finset.add_sum_erase (N.erase a) (fun v => AuxNs4528.aux_sym_281 v (z v) (aux_sym_48 p N z)) hb'
  have h3 := aux_le_lem_9754 hab (h.aux_sym_2786 a ha b hb hab) H.fin
  have heq := H.eq
  refine ⟨?_, fun v aux_sym_6589 => sub_nonneg.2 (h.aux_le_lem_1022 (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase aux_sym_6589)) _)⟩
  rw [sum_eq_lem_50] at heq
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb',
    Finset.card_erase_of_mem ha]
  push_cast [Nat.sub_sub, Nat.cast_sub (Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩)]
  linarith

theorem AuxNs3321.aux_le_lem_8581 (h : AuxNs3321 N z n) (h2 : 2 ≤ N.card) :
    aux_sym_2804 (aux_sym_48 p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hn := aux_sym_5535 h ⟨a, ha⟩
  have := h.aux_lem_504 ha hb hab
  have := Finset.sum_nonneg this.2
  have hk : (2 : ℝ) ≤ N.card := by exact_mod_cast h2
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (mul_nonneg (by linarith) hn) hc)]

structure aux_sym_5497 (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (n : ℝ) (w : aux_sym_3096 p M) :
    Prop where
  fin : w.AuxNs1207
  norm : aux_sym_2804 w = n
  con : ∀ v ∈ N, AuxNs4528.aux_sym_281 v (z v) w = n ^ 2
  dg : w.aux_sym_92 = 2 * n ^ 2
theorem aux_sym_5497.mono (h : aux_sym_5497 N z n w) (hT : T ⊆ N) : aux_sym_5497 T z n w :=
  ⟨h.fin, h.norm, fun v aux_sym_6589 => h.con v (hT aux_sym_6589), h.dg⟩

theorem aux_sym_5497.aux_sym_377 (h : aux_sym_5497 N z n w) : AuxNs4528.AuxNs6552 N z w = (N.card - 2) * n ^ 2 := by
  rw [sum_eq_lem_50, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring

theorem aux_sym_5497.aux_sym_347 (h : aux_sym_5497 N z n w) {v} (aux_sym_6589 : v ∈ N) (hn : aux_sym_2804 (z v) = n) :
    w.aux_sym_347 v = z v := by
  have h1 : n ^ 2 ≤ aux_sym_6129 (z v) (w.aux_sym_347 v) := h.con v aux_sym_6589 ▸ AuxNs4528.aux_le_lem_9326 w v (z v)
  have hd := dist_lem (w.aux_sym_347 v) (z v)
  rw [AuxNs4528.aux_eq_lem_8989, h.norm, hn, aux_sym_876] at hd
  exact dist_le_zero.1 (by nlinarith)

private theorem nnreal_eq_lem_70 {k : ℕ} (h2 : 2 ≤ k) : (((k - 2 : ℕ) : ℝ≥0) : ℝ) = k - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub h2]
  norm_num

private theorem AuxNs3321.aux_sym_9200 (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card)
    (hS : aux_sym_2804 (aux_sym_48 p N z) = (N.card - 2) * n) {v} (aux_sym_6589 : v ∈ N) :
    AuxNs4528.aux_sym_281 v (z v) (aux_sym_48 p N z) = n * aux_sym_2804 (aux_sym_48 p N z) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (by rw [Finset.card_erase_of_mem aux_sym_6589]; omega : 1 < (N.erase v).card)
  have h_step_37996 : v ∈ (N.erase a).erase b := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hb).symm,
    Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, aux_sym_6589⟩⟩
  obtain ⟨h1, h2⟩ := h.aux_lem_504 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have e : aux_sym_2804 (aux_sym_48 p N z) ^ 2 = (N.card - 2) * n * aux_sym_2804 (aux_sym_48 p N z) := by rw [hS]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith [Finset.sum_nonneg h2]) v h_step_37996
  linarith

theorem AuxNs3321.aux_exists_lem_401 (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ aux_sym_2804 (aux_sym_48 p N z)) : ∃ w : aux_sym_3096 p M, aux_sym_5497 N z n w := by
  have H := aux_lem_17755 p N z
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  have hnorm := le_antisymm (h.aux_le_lem_8581 (by omega)) hS
  have aux_sym_4448 : (aux_sym_48 p N z).aux_sym_92 = 2 * (n * aux_sym_2804 (aux_sym_48 p N z)) := by
    have heq := H.eq
    rw [sum_eq_lem_50, Finset.sum_congr rfl fun v aux_sym_6589 => h.aux_sym_9200 h3 hnorm aux_sym_6589, Finset.sum_const,
      nsmul_eq_mul, hnorm] at heq
    rw [hnorm]
    nlinarith
  have hc : (N.card : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • aux_sym_48 p N z, H.fin.smul _, ?_, fun v aux_sym_6589 => ?_, ?_⟩
  on_goal 1 => rw [aux_eq_lem_14871]
  on_goal 2 => rw [AuxNs4528.eq_of_nnreal_lem_86, h.aux_sym_9200 h3 hnorm aux_sym_6589]
  on_goal 3 => rw [aux_eq_lem_8576, aux_sym_4448]
  all_goals rw [hnorm, NNReal.coe_inv, nnreal_eq_lem_70 (by omega)]; field_simp

theorem le_of_nnreal_lem_112 {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) (c : ℝ≥0) {r : ℝ} (h₁ : aux_sym_2804 ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ AuxNs4528.AuxNs6552 N z ξ) : c ^ 2 * r ≤ aux_sym_2804 (aux_sym_48 p N z) ^ 2 := by
  have H := (aux_lem_17755 p N z).aux_sym_9212 (hξ.smul c)
  rw [AuxNs4528.eq_of_nnreal_lem_238, aux_eq_lem_14871] at H
  nlinarith [sq_nonneg (dist (c • ξ) (aux_sym_48 p N z)), mul_le_mul_of_nonneg_left h₂ c.2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ))]

theorem aux_sym_5497.card_eq_lem_92 (hw : aux_sym_5497 N z n w) (h : AuxNs3321 N z n) (h2 : 2 ≤ N.card) :
    aux_sym_48 p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  refine ((aux_lem_17755 p N z).aux_eq_lem_154 (hw.fin.smul _) ?_).symm
  rw [AuxNs4528.eq_of_nnreal_lem_238, aux_eq_lem_14871, hw.aux_sym_377, hw.norm, nnreal_eq_lem_70 h2]
  nlinarith [pow_le_pow_left₀ (aux_sym_6881 _) (h.aux_le_lem_8581 h2) 2]

theorem aux_sym_5497.aux_sym_7026 (hw : aux_sym_5497 N z n w) {v} (aux_sym_6589 : v ∈ N) (hn : aux_sym_2804 (z v) = n) (h0 : 0 < n)
    {θ : ℝ≥0} (hθ : θ ≤ 1) (η : aux_sym_3096 p M) :
    (1 - θ) * aux_sym_6129 w η ≤ AuxNs4528.aux_sym_281 v (z v) η - AuxNs4528.aux_sym_281 v (θ • z v) η := by
  have h_step_23956 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hdist : dist (θ • z v) (z v) = (1 - θ) * n := by
    have hd := dist_lem (θ • z v) (z v)
    rw [aux_eq_lem_14871, hn, aux_sym_1725, aux_sym_2604, hn] at hd
    exact (pow_left_inj₀ dist_nonneg (by nlinarith [θ.2]) two_ne_zero).1 (by rw [hd]; ring)
  have h_step_41736 : AuxNs4528.aux_sym_281 v (θ • z v) w ≤ θ * n ^ 2 := (AuxNs4528.aux_le_lem_9326 w v _).trans_eq <| by
    rw [hw.aux_sym_347 aux_sym_6589 hn, aux_sym_1725, aux_sym_2604, hn]
  have h_step_45986 := AuxNs4528.aux_le_lem_8048 (ξ := w) (η := η) (s := v) (z := θ • z v) (z' := z v) (by
    rw [hdist, hw.norm, hw.con v aux_sym_6589]
    nlinarith)
  rw [hdist, hw.norm] at h_step_45986
  exact le_of_mul_le_mul_left (by linarith) h0

theorem aux_sym_5497.card_le_of_nnreal_lem_10 (hw : aux_sym_5497 N z n w) (h : AuxNs3321 N z n) (h2 : 2 ≤ N.card)
    (h0 : 0 < n) {θ : ℝ≥0} (hθ : θ ≤ 1) {η : aux_sym_3096 p M} (hη : η.AuxNs1207) :
    AuxNs4528.AuxNs6552 N (fun v => θ • z v) η ≤ (N.card * θ - 2) * aux_sym_6129 w η := by
  have hle := (aux_lem_17755 p N z).le η hη
  rw [hw.card_eq_lem_92 h h2, eq_of_nnreal_lem_359, nnreal_eq_lem_70 h2, aux_sym_876] at hle
  have hsum := Finset.sum_le_sum fun v (aux_sym_6589 : v ∈ N) => hw.aux_sym_7026 aux_sym_6589 (h.norm v aux_sym_6589) h0 hθ η
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [sum_eq_lem_50] at hle ⊢
  nlinarith

theorem AuxNs3321.eq_zero_of_nnreal_card_lem (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ aux_sym_2804 (aux_sym_48 p N z)) {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) :
    aux_sym_2804 (aux_sym_48 p N fun v => θ • z v) = 0 := by
  have H := aux_lem_17755 p N fun v => θ • z v
  have aux_sym_8921 : AuxNs4528.AuxNs6552 N (fun v => θ • z v) (aux_sym_48 p N fun v => θ • z v) ≤ 0 := by
    rcases (aux_sym_5535 h (Finset.card_pos.1 (by omega))).lt_or_eq with hpos | aux_sym_6647
    · obtain ⟨w, hw⟩ := h.aux_exists_lem_401 h3 hS
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have := hw.card_le_of_nnreal_lem_10 h (by omega) hpos (θ := θ)
        (by rw [← NNReal.coe_le_coe]; push_cast; nlinarith [θ.2]) H.fin
      rwa [hθ, sub_self, zero_mul] at this
    · rw [sum_eq_lem_50, sub_nonpos]
      exact (Finset.sum_nonpos fun v aux_sym_6589 => by
        simpa [aux_eq_lem_14871, h.norm v aux_sym_6589, ← aux_sym_6647] using
          aux_le_lem_1934 v (θ • z v) (aux_sym_48 p N fun v => θ • z v)).trans
        ENNReal.toReal_nonneg
  rw [H.eq] at aux_sym_8921
  nlinarith [aux_sym_6881 (aux_sym_48 p N fun v => θ • z v)]

theorem aux_sym_5497.le_of_card_sum_lem_2 (hw : aux_sym_5497 N z n w) (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card)
    {y : aux_sym_6424 M} (hy : 0 ≤ ∑ v ∈ N, aux_sym_6129 (z v) y) : 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ y) w := by
  have hle := (aux_lem_17755 p N z).le (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 K p) y) (by simp [AuxNs4528.AuxNs1207, AuxNs4528.aux_eq_zero_lem_167])
  rw [AuxNs4528.sum_eq_lem_863, hw.card_eq_lem_92 h (by omega), eq_of_nnreal_lem_359, nnreal_eq_lem_70 (by omega)] at hle
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

private theorem aux_sym_5497.card_le_lem_103 (hw : aux_sym_5497 N z n w) (h : AuxNs3321 N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, aux_sym_6129 (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ AuxNs4528.AuxNs6552 N (fun v => z v ⊞₂ z' v) w := by
  have hsum : ∑ v ∈ N, n ^ 2 ≤ ∑ v ∈ N, AuxNs4528.aux_sym_281 v (z v ⊞₂ z' v) w :=
    Finset.sum_le_sum fun v aux_sym_6589 => by
      linarith [hw.con v aux_sym_6589, AuxNs4528.aux_le_lem_10053 (ξ := w) (s := v) (z := z v) (z' := z' v),
        hw.le_of_card_sum_lem_2 h h3 (Finset.sum_eq_zero fun a ha => h0 a ha v aux_sym_6589).ge]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [sum_eq_lem_50, hw.dg]
  linarith

theorem aux_sym_5497.card_le_lem_305 (hw : aux_sym_5497 N z n w) (hw' : aux_sym_5497 N z' n' w') (h : AuxNs3321 N z n)
    (h' : AuxNs3321 N z' n') (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, aux_sym_6129 (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ aux_sym_2804 (aux_sym_48 p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hd := hw.card_le_lem_103 h h3 h0
  have hd' := hw'.card_le_lem_103 (z' := z) h' h3 fun a ha b hb =>
    (aux_sym_876 _ _).trans (h0 b hb a ha)
  simp only [aux_sym_7494 (z' _)] at hd'
  have hsup := AuxNs4528.aux_le_lem_7187 N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin
  have hip : aux_sym_6129 w w' ≤ 0 := by
    have := AuxNs4528.aux_le_lem_412 w w' a
    rwa [hw.aux_sym_347 ha (h.norm a ha), hw'.aux_sym_347 ha (h'.norm a ha), h0 a ha a ha] at this
  have hnorm : aux_sym_2804 (w ⊞₂ w') ^ 2 ≤ n ^ 2 + n' ^ 2 := by
    rw [aux_eq_lem_15214, hw.norm, hw'.norm]
    linarith
  have key := le_of_nnreal_lem_112 (hw.fin.box hw'.fin) ((N.card - 2 : ℕ) : ℝ≥0) hnorm
    (by rw [nnreal_eq_lem_70 (by omega)]; linarith)
  rwa [nnreal_eq_lem_70 (by omega)] at key

end aux_sym_4249.aux_sym_1256
