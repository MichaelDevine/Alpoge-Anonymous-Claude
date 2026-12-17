module

public import Proofs.Integration.IntegralPrimeExp
public import Proofs.Galois.GaloisNumberFieldAlgHom9
public import Proofs.Measure.MeasurableMeasureIntegrableLe36
public import Proofs.Measure.MeasureIntegralGaloisLe4

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace aux_sym_10207

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_2208 (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def algHomDef_93 (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : aux_sym_4209 L := fun τ => aux_sym_2208 a₀ (f τ)

namespace AuxNs3964

variable (E : AuxNs3964 L)

def flat (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : AuxNs2220 L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.aux_sym_3794 j)⌋₊


section Block

variable {E} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

structure AlgHomExpLogStruct (E : AuxNs3964 L) (a₀ : ℝ) (S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ) (n J : ℕ) : Prop where
  fld_1948 : 0 < a₀
  nonneg : ∀ k τ u, 0 ≤ S k τ u
  nat : ∀ k τ u, ∃ m : ℕ, S k τ u = m
  sum_le : ∀ τ u, ∑ k, S k τ u ≤ n
  aux_sym_9193 : ∀ k k' τ u, k ≠ k' → S k τ u = 0 ∨ S k' τ u = 0
  aux_sym_3054 : ∀ k, ∃ u₀ : ℝ, ∀ τ u, S k τ u ≠ 0 → u₀ ≤ u ∧ u ≤ u₀ + Real.log 2
  supp : ∀ k τ u, S k τ u ≠ 0 → E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expDef_32 (E.aux_sym_7328 - E.m₁)
  aux_sym_2134 : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
    ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u'

theorem log_le_of_alg_hom_lem_2 {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.aux_sym_3794 j) : (E.flat a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) :=
  AuxNs5117.log_le_of_alg_hom_lem_3 hf τ hμ

theorem log_eq_of_alg_hom_lem {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (aux_sym_1276 : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.aux_sym_3794 j)
    (hc : ∀ μ' ∈ E.aux_sym_3794 j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (E.flat a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) :=
  AuxNs5117.log_eq_of_alg_hom_lem_2 aux_sym_1276 hμ hc

theorem aux_lem_8200 (h : AlgHomExpLogStruct E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ (S k) τ j ≤ n := by
  have h1 := log_le_of_alg_hom_lem_2 (a₀ := a₀) (h.nonneg k) τ (AuxNs5117.exp_mem_lem_8 E j)
  have h2 : S k τ (Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233))) ≤ n :=
    le_trans (Finset.single_le_sum (f := fun k => S k τ (Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233))))
      (fun k _ => h.nonneg k τ _) (Finset.mem_univ k)) (h.sum_le τ _)
  exact_mod_cast h1.trans h2

theorem log_ne_zero_of_alg_hom_lem (h : AlgHomExpLogStruct E a₀ S n J) {k : κ} {σ : L ≃ₐ[ℚ] L} {i : ℕ}
    (aux_sym_8036 : E.flat a₀ (S k) σ i ≠ 0) :
    S k σ (Real.log a₀ - Real.log E.g.β - i * E.N₁ * E.g.η - E.auxDef_5233) ≠ 0 := by
  have h1 := log_le_of_alg_hom_lem_2 (a₀ := a₀) (h.nonneg k) σ (AuxNs5117.exp_mem_lem_8 E i)
  rw [AuxNs5117.exp_log_lem_5 E h.fld_1948] at h1
  have h2 : (1 : ℝ) ≤ E.flat a₀ (S k) σ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 aux_sym_8036
  intro h0
  rw [h0] at h1
  linarith

theorem of_alg_hom_lem_31 (h : AlgHomExpLogStruct E a₀ S n J) (k : κ) {σ σ' : L ≃ₐ[ℚ] L} {i i' : ℕ}
    (hx : E.flat a₀ (S k) σ i ≠ 0) (hx' : E.flat a₀ (S k) σ' i' ≠ 0) (hii : i' + E.m₁ ≤ i) : False := by
  obtain ⟨u₀, h_step_22970⟩ := h.aux_sym_3054 k
  have A := h_step_22970 σ _ (log_ne_zero_of_alg_hom_lem h hx)
  have B := h_step_22970 σ' _ (log_ne_zero_of_alg_hom_lem h hx')
  have h_step_25930 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.aux_sym_10850
  have hP : Real.log 2 < Real.log E.P := Real.log_lt_log (by norm_num) (by linarith)
  have h_step_6298 : ((E.N₁ : ℝ) * E.m₁ * E.g.η) = Real.log E.P := E.aux_sym_5647
  have hii' : ((i' : ℝ) + E.m₁) ≤ i := by exact_mod_cast hii
  have hN : (0 : ℝ) ≤ E.N₁ * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.fld_2681.le
  have : ((i' : ℝ) + E.m₁) * (E.N₁ * E.g.η) ≤ i * (E.N₁ * E.g.η) := mul_le_mul_of_nonneg_right hii' hN
  nlinarith

theorem eq_of_alg_hom_lem_83 (h : AlgHomExpLogStruct E a₀ S n J) (k : κ) {x x' : (L ≃ₐ[ℚ] L) × ℕ} (hx : E.flat a₀ (S k) x.1 x.2 ≠ 0)
    (hx' : E.flat a₀ (S k) x'.1 x'.2 ≠ 0) (ht : E.auxDef_12773 x = E.auxDef_12773 x') : x = x' := by
  obtain ⟨τ, j⟩ := x
  obtain ⟨τ', j'⟩ := x'
  simp only [auxDef_12773, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  generalize hq : (E.aux_sym_7328 - 1 - j) / E.m₁ = q at h1 h2
  generalize hq' : (E.aux_sym_7328 - 1 - j') / E.m₁ = q' at h1 h2
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact of_alg_hom_lem_31 h k hx hx' (by omega)
  · subst heq
    have hj : j = j' := by omega
    subst hj
    rw [mul_left_cancel h1]
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    exact of_alg_hom_lem_31 h k hx' hx (by omega)

open Classical in
theorem finset_sum_le_of_alg_hom_lem (h : AlgHomExpLogStruct E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.aux_sym_7328 + 1), ∑ k, S k (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (t : (L ≃ₐ[ℚ] L) × ℕ) :
    ∑ k, ∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = t),
      (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤ M := by
  set F := (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = t) with hF
  set u := Real.log a₀ - Real.log E.g.β - t.2 * E.N₁ * E.g.η - E.auxDef_5233 with hu
  let q : (L ≃ₐ[ℚ] L) × ℕ → ℕ := fun x => (E.aux_sym_7328 - 1 - x.2) / E.m₁
  have key : ∀ x ∈ F, x.1 = E.aux_sym_2504 ^ q x * t.1 ∧ x.2 + q x * E.m₁ = t.2 := by
    intro x hx
    have ht := (Finset.mem_filter.1 hx).2
    simp only [auxDef_12773, Prod.ext_iff] at ht
    refine ⟨?_, ht.2⟩
    rw [← ht.1, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have h_step_6298 : Real.log E.P = (E.N₁ : ℝ) * E.m₁ * E.g.η := E.aux_sym_5647.symm
  have hb : ∀ k, ∀ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤
      S k (E.aux_sym_2504 ^ q x * t.1) (u + q x * Real.log E.P) := by
    intro k x hx
    obtain ⟨h1, h2⟩ := key x hx
    have hm := log_le_of_alg_hom_lem_2 (a₀ := a₀) (h.nonneg k) x.1 (AuxNs5117.exp_mem_lem_8 E x.2)
    rw [AuxNs5117.exp_log_lem_5 E h.fld_1948] at hm
    convert hm using 2
    · exact h1.symm
    · rw [hu, h_step_6298, ← h2]; push_cast; ring
  have inj : ∀ x ∈ F, ∀ y ∈ F, q x = q y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := key x hx
    obtain ⟨hy1, hy2⟩ := key y hy
    refine Prod.ext ?_ ?_
    · rw [hx1, hy1, hxy]
    · rw [hxy] at hx2; omega
  have sub : F.image q ⊆ Finset.range (E.aux_sym_7328 + 1) := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _) |>.trans
      (Nat.sub_le _ _)))
  calc ∑ k, ∑ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ)
      ≤ ∑ k, ∑ x ∈ F, S k (E.aux_sym_2504 ^ q x * t.1) (u + q x * Real.log E.P) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x hx => hb k x hx
    _ = ∑ x ∈ F, ∑ k, S k (E.aux_sym_2504 ^ q x * t.1) (u + q x * Real.log E.P) := Finset.sum_comm
    _ = ∑ i ∈ F.image q, ∑ k, S k (E.aux_sym_2504 ^ i * t.1) (u + i * Real.log E.P) :=
        (Finset.sum_image (f := fun i : ℕ => ∑ k, S k (E.aux_sym_2504 ^ i * t.1) (u + i * Real.log E.P)) inj).symm
    _ ≤ ∑ i ∈ Finset.range (E.aux_sym_7328 + 1), ∑ k, S k (E.aux_sym_2504 ^ i * t.1) (u + i * Real.log E.P) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => Finset.sum_nonneg fun k _ => h.nonneg _ _ _
    _ ≤ M := hM t.1 u

theorem alg_hom_card_le_lem_14 (h : AlgHomExpLogStruct E a₀ S n J) (m : ℕ) :
    ∑ k, auxDef_1180 m (algHomDef_93 a₀ (S k)) (E.aux_sym_205 (E.flat a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.aux_sym_7328 * E.g.η + J * (E.auxDef_5233 + 2 * E.g.η)) :=
  AuxNs5117.aux_le_lem_7963 E h.fld_1948 h.nonneg h.nat h.sum_le h.supp h.aux_sym_2134 m

theorem alg_hom_card_le_lem_12 (h : AlgHomExpLogStruct E a₀ S n J) (Z U : ℝ) :
    a₀ * integralExpLogDef E.P E.aux_sym_2504 Z U (∑ k, S k) -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.expDef_32 (E.aux_sym_7328 - E.m₁) / E.P *
          ((J + 1) * E.auxDef_5233 + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.AuxStruct7 (fun τ j => ∑ k, E.flat a₀ (S k) τ j) := by
  classical
  choose s hs aux_sym_8090 using h.aux_sym_2134
  have h_step_55675 : (∑ k, S k) = fun τ u => ∑ k, S k τ u := by
    funext τ u
    simp only [Finset.sum_apply]
  rw [h_step_55675]
  refine AuxNs5117.aux_lem_5392 E h.fld_1948 (s := s) (fun σ u => Finset.sum_nonneg fun k _ => h.nonneg k σ u)
    (fun σ u => h.sum_le σ u) ?_ hs ?_ ?_ Z U
  · intro σ u aux_sym_8036
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
    exact h.supp k σ u hk
  · intro σ u u' aux_sym_6589
    exact Finset.sum_congr rfl fun k _ => aux_sym_8090 σ k u u' aux_sym_6589
  · intro σ j _ aux_sym_6589 μ hμ
    have hconst : ∀ k, ∀ μ' ∈ E.aux_sym_3794 j, S k σ (Real.log (a₀ / μ')) = S k σ (Real.log (a₀ / μ)) :=
      fun k => AuxNs5117.log_eq_of_exp_finset_lem E h.fld_1948 (aux_sym_8090 σ k) aux_sym_6589 hμ
    show ∑ k, S k σ (Real.log (a₀ / μ)) = ((∑ k, E.flat a₀ (S k) σ j : ℕ) : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun k _ => (log_eq_of_alg_hom_lem (h.nat k) hμ (hconst k)).symm

end Block

end AuxNs3964

end aux_sym_10207
