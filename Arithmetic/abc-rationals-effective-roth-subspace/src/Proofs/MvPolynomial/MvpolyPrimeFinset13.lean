import Proofs.MvPolynomial.MvpolySubmodulePrime15
import Proofs.WittVector.WittMvpolySubmoduleMem17
import Proofs.MvPolynomial.MvpolyFinsetCoeffMem2

noncomputable section

namespace aux_sym_4781.AuxNs3761

open MvPolynomial aux_sym_6310

def aux_decl_98 {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → aux_sym_8528.mvpolyDef_24 R s
    m) (M' : R)
    (N : ℕ) (Q : aux_sym_8528.mvpolyDef_24 R s m) : aux_sym_8528.mvpolyDef_24 R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem aux_eq_lem_6357 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H) {M M' : R} {g : ℕ} (h_step_24407 : M * M' = 1) (hM : M ∈ Φ.space
        g)
    (hM' : M' ∈ Φ.space g) (N d B : ℕ) (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) :
    ∃ U ∈ Φ.space (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨M' ^ k, Φ.mono (by gcongr; omega) (aux_mem_lem_2779 Φ hM' k), by rw [pow_add, mul_comm]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨M ^ k, Φ.mono (by gcongr; omega) (aux_mem_lem_2779 Φ hM k), ?_⟩
    rw [pow_add, mul_left_comm, ← mul_pow, h_step_24407, one_pow, mul_one]

private theorem mvpoly_finsupp_eq_lem {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, smul_eq_mul, ← map_pow,
    ← map_prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

private theorem finsupp_eq_lem_164 {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem sum_eq_lem_746 (p : ℕ) {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (aux_sym_8528.auxDef_4189 p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [aux_sym_8528.auxDef_4189, mul_ite]

private theorem finsupp_sum_mem_lem (p : ℕ) {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) *
        ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (aux_sym_8528.auxDef_1566 p) b : ℤ) -
        ∑ i, (auxDef_8027 g i₀ i : ℤ) * (Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b : ℤ) := by
  simp only [finsupp_eq_lem_164, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∑ i, (auxDef_8027 g i₀ i : ℤ) * ((b v : ℤ) * (aux_sym_8528.auxDef_4189 p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (auxDef_8027 g i₀ i : ℤ) * (aux_sym_8528.auxDef_4189 p i v : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, sum_eq_lem_746 p (fun i => (auxDef_8027 g i₀ i : ℤ)) v]
  simp only [aux_sym_8528.auxDef_1566]
  push_cast
  ring

private theorem sum_of_coeff_lem {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        aux_sym_8528.mvpolyDef_24 R s m) (Q : aux_sym_8528.mvpolyDef_24 R s m)
    (h_step_24407 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, coeffDef_2 p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_step_45126 : ∀ b ∈ Q.support, finsuppDef p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) (α : ℕ)
    (hα : α ≥ 8 * g) :
    coeffDef_2 p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (auxDef_8027 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m))
      (aux_decl_98 i₀ η M' (l * p ^ m) Q) := by
  set Ψ := aux_decl_708 p K Φ m g α i₀
  let φ : Fin s × Fin m → aux_sym_8528.mvpolyDef_24 R s m := fun v => if v.1 = i₀ then η v.2 else X v
  let aux_sym_4185 : Fin s × Fin m → ℤ := fun v =>
    (α * ((v.2 : ℕ) + 1) - auxDef_8027 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
  have h_step_18435 : ∀ v, C (M' ^ aux_sym_8528.auxDef_4189 p i₀ v) * φ v ∈ Ψ.F (aux_sym_4185 v) := by
    intro v
    by_cases aux_sym_6589 : v.1 = i₀
    · have h := (aux_iff_lem_230 Φ m g α i₀ _ _).mpr (hη α hα v.2)
      simp only [φ, aux_sym_4185, aux_sym_8528.auxDef_4189, auxDef_8027, aux_sym_6589]
      exact_mod_cast h
    · simpa [φ, aux_sym_4185, aux_sym_8528.auxDef_4189, aux_sym_6589] using aux_mem_lem_2746 Φ m g α i₀ v
  rw [← aux_iff_lem_230 Φ m, aux_decl_98, Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨h_step_39178, hwt, -⟩ := h_step_45126 b hb
  obtain ⟨U, hU, h_step_21540⟩ := aux_eq_lem_6357 Φ h_step_24407 hM hM' (l * p ^ m)
    (Finsupp.weight (aux_sym_8528.auxDef_4189 p i₀) b) (c * p ^ m)
        (by zify; linarith [(abs_le.mp (h_step_39178 i₀)).1])
    (by zify; linarith [(abs_le.mp (h_step_39178 i₀)).2])
  have heq : C (M' ^ (l * p ^ m)) * aeval φ (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U * b.prod
          fun v e => (C (M' ^ aux_sym_8528.auxDef_4189 p i₀ v) * φ v) ^ e := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul,
      ← mvpoly_finsupp_eq_lem (τ := Fin s × Fin m) (aux_sym_8528.auxDef_4189 p i₀) M' b, h_step_21540, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) * aux_sym_4185 v ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (auxDef_8027 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [finsupp_sum_mem_lem p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (aux_sym_8528.auxDef_1566 p) b : ℤ) ≤ α * w₀ := by gcongr
    have h2 : ∑ i, (auxDef_8027 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (auxDef_8027 g i₀ i : ℤ) * (Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h_step_39178 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact aux_mono_lem_30 Φ m g α i₀ hle <| Ψ.mul (Ψ.mul
    (aux_mem_lem_1399 Φ m g α i₀ D _ (hD b)) (aux_mem_lem_1399 Φ m g α i₀ _ U hU))
    (sum_prod_mem_of_finset_lem_9 Ψ b.support _ _ fun v _ => aux_mem_lem_2247 Ψ (h_step_18435 v) (b v))

theorem coeff_mem_lem_48 {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m →
        aux_sym_8528.mvpolyDef_24 R s m) (Q : aux_sym_8528.mvpolyDef_24 R s m)
    (h_step_24407 : M * M' = 1) (hM : M ∈ Φ.space g) (hM' : M' ∈ Φ.space g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, coeffDef_2 p K Φ g α i₀
      ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (h_step_45126 : ∀ b ∈ Q.support, finsuppDef p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    AuxNs5760 (aux_sym_8528.auxDef_1566 p) w₀ (aux_decl_98 i₀ η M' (l * p ^ m) Q) ∧
      ∀ y ≥ c, ∀ b, finsuppDef p l y w₀ b →
        (aux_decl_98 i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.space (D + 25 * g * s * y * p ^ m) := by
  have key := sum_of_coeff_lem Φ i₀ η Q h_step_24407 hM hM' hη h_step_45126 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    set Z : ℤ := (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (auxDef_8027 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (auxDef_8027 g i₀ i : ℤ) * (Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b : ℤ)
    refine (MvPolynomial.mem_support_iff.mp hb) ((key (8 * g + Z.toNat + 1) (by omega) b).1 ?_)
    have aux_sym_5944 : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (aux_sym_8528.auxDef_1566 p) b : ℤ) := by omega
    have aux_sym_8200 : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (aux_sym_8528.auxDef_1566 p) b : ℤ) :=
            by gcongr
    simp only [finsuppSumDef_12]
    push_cast at aux_sym_8200 ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨h_step_39178, -, aux_sym_5848⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have h_step_52055 : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (auxDef_8027 g i₀ i : ℤ) * (Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b : ℤ) ≤
        ∑ i, (auxDef_8027 g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) =
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr : (auxDef_8027 g i₀ i : ℤ) ≤ 8 * g := by
        unfold auxDef_8027; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (h_step_39178 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b : ℤ)
          -
        ((l : ℤ) - c) * (p : ℤ) ^ m ≤ (y + c) * (p : ℤ) ^ m by linarith)
        (show (0 : ℤ) ≤ auxDef_8027 g i₀ i by positivity)
      have h2 := mul_le_mul_of_nonneg_right hr
        (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (aux_sym_8528.auxDef_1566 p) b + y * (p : ℤ) ^ m :=
        by exact_mod_cast aux_sym_5848
    have e1 := mul_le_mul_of_nonneg_left
      (show (w₀ : ℤ) - Finsupp.weight (aux_sym_8528.auxDef_1566 p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) := by gcongr
    have aux_sym_7858 : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤
        s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by gcongr
    have aux_sym_755 : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [finsuppSumDef_12]
    push_cast at hsum ⊢
    linarith

end aux_sym_4781.AuxNs3761
