module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField19
public import Proofs.General.AuxLemmas1051
public import Proofs.General.AuxLemmas1222

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace AuxNs3512.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ}

theorem mem_of_poly_complex_lem {q : ℂ[X]} (m : q.Monic) (h : ∀ i, q.coeff i ∈ O) {z : ℂ} (e : q.eval z = 0) : z ∈ O := by
  obtain ⟨r, r1, -, aux_sym_1252⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap O ℂ) q).2 fun i => ⟨⟨_, h i⟩, rfl⟩) m
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨r, aux_sym_1252, by rwa [← eval_map, r1]⟩ : IsIntegral O z)
  exact y.2
theorem aux_sym_1474 {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n ∈ O) : z ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem aux_sym_8046 (P : aux_sym_2504) : P.u ≠ 0 := fun h => aux_ne_zero_lem_948 P.τ (by rw [← P.aux_sym_8326, h]; simp)
theorem aux_sym_3718 (P : aux_sym_2504) : aux_sym_10519 P.τ = P.c₄ ^ 3 := by
  rw [← aux_lem_26786.2.2.2.1, aux_sym_4549, ← P.aux_sym_8326, aux_sym_2504.c₄]; ring
theorem aux_eq_lem_540 (P : aux_sym_2504) : aux_sym_10519 P.τ - 1728 = P.c₆ ^ 2 := by
  have h := P.aux_sym_8326
  have := aux_sym_8046 P
  rw [complexDef_55] at h
  rw [aux_sym_3718, aux_sym_2504.c₄, aux_sym_2504.c₆]
  field_simp
  linear_combination (-1728) * h
theorem aux_eq_lem_2406 (τ : ℍ) : ∃ P : aux_sym_2504, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (complexDef_55 τ) (by norm_num : 0 < 6); ⟨⟨τ, u, h⟩, rfl⟩
def aux_sym_47 (g : SL(2, ℤ)) (P : aux_sym_2504) : aux_sym_2504 := ⟨g • P.τ, AuxNs345.complexDef_63 g P.τ ^ 2 * P.u, by
  rw [(AuxNs345.aux_eq_lem_6740 g P.τ).2.2, ← P.aux_sym_8326]; ring⟩
theorem aux_ne_zero_lem_315 (g : SL(2, ℤ)) (P : aux_sym_2504) : AuxNs345.complexDef_63 g P.τ ≠ 0 := fun h => aux_sym_8046 (aux_sym_47 g P) (by simp [aux_sym_47, h])
theorem aux_eq_lem_3782 (g : SL(2, ℤ)) (P : aux_sym_2504) : (aux_sym_47 g P).c₄ = P.c₄ := by
  have := aux_ne_zero_lem_315 g P
  simp only [aux_sym_47, aux_sym_2504.c₄, (AuxNs345.aux_eq_lem_6740 g P.τ).1]; field_simp
theorem aux_eq_lem_8089 (g : SL(2, ℤ)) (P : aux_sym_2504) : (aux_sym_47 g P).c₆ = P.c₆ := by
  have := aux_ne_zero_lem_315 g P
  simp only [aux_sym_47, aux_sym_2504.c₆, (AuxNs345.aux_eq_lem_6740 g P.τ).2.1]; field_simp
def aux_sym_2829 (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) : Fin 2 → ZMod N := aux_sym_27 N (g⁻¹).1 *ᵥ a
theorem aux_sym_6601 (X Y : aux_sym_10380) : aux_sym_27 N (X * Y) = aux_sym_27 N X * aux_sym_27 N Y := Matrix.map_mul (f := Int.castRingHom (ZMod N))
theorem eq_of_zmod_lem_67 (a : Fin 2 → ZMod N) : aux_sym_2829 1 a = a := by simp [aux_sym_2829, aux_sym_27]
theorem eq_of_zmod_lem_192 (g h : SL(2, ℤ)) (a : Fin 2 → ZMod N) : aux_sym_2829 (g * h) a = aux_sym_2829 h (aux_sym_2829 g a) := by
  rw [aux_sym_2829, _root_.mul_inv_rev]
  exact (congrArg (· *ᵥ a) (aux_sym_6601 (h⁻¹).1 (g⁻¹).1)).trans (mulVec_mulVec ..).symm
theorem aux_injective_lem_69 (g : SL(2, ℤ)) : Function.Injective (aux_sym_2829 (N := N) g) := fun a b e => by
  simpa only [← eq_of_zmod_lem_192, mul_inv_cancel, eq_of_zmod_lem_67] using congrArg (aux_sym_2829 g⁻¹) e
theorem ne_zero_of_zmod_lem_3 (g : SL(2, ℤ)) {a : Fin 2 → ZMod N} (h : a ≠ 0) : aux_sym_2829 g a ≠ 0 :=
  fun e => h (aux_injective_lem_69 g (e.trans (mulVec_zero _).symm))
theorem eq_of_zmod_lem_252 [Fact (1 < N)] (g : SL(2, ℤ)) (P : aux_sym_2504) (a : Fin 2 → ZMod N) : (aux_sym_47 g P).x N a = P.x N (aux_sym_2829 g a) := by
  have := aux_ne_zero_lem_315 g P
  have e := AuxNs345.matrix_zmod_lem_6 N g (aux_sym_2829 g a) P.τ
  rw [show g.1.map ((↑) : ℤ → ZMod N) *ᵥ aux_sym_2829 g a = aux_sym_2829 g⁻¹ (aux_sym_2829 g a) by rw [aux_sym_2829.eq_1 g⁻¹, inv_inv], ← eq_of_zmod_lem_192,
    mul_inv_cancel, eq_of_zmod_lem_67] at e
  simp only [aux_sym_47, aux_sym_2504.x, e]; field_simp

variable (O N) in
def AuxNs4335 [Fact (1 < N)] : Subring (aux_sym_2504 → ℂ) where
  carrier := {F | ∃ (f : ℍ → ℂ) (A : ℕ) (φ : PowerSeries O), AuxNs1619 N A f (φ.map O.subtype) ∧ ∀ P, F P = f P.τ}
  mul_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ * g τ, A + B, φ * ψ, by
    rw [map_mul]; exact a.mul (zero_lt_one.trans Fact.out) c, fun P => by rw [Pi.mul_apply, b, d]⟩
  add_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ + g τ, A + B, .X ^ B * φ + .X ^ A * ψ, by
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X]
    exact (a.power_series_of_complex_lem_3 B).add (add_comm B A ▸ c.power_series_of_complex_lem_3 A), fun P => by rw [Pi.add_apply, b, d]⟩
  neg_mem' := fun ⟨f, A, φ, a, b⟩ => ⟨fun τ => -1 * f τ, A, -φ, by simpa using a.aux_lem_188 (-1), fun P => by simp [b]⟩
  zero_mem' := ⟨0, 0, 0, fun τ => by simp, fun _ => rfl⟩
  one_mem' := ⟨1, 0, 1, fun τ => by
    simpa [PowerSeries.coeff_one] using hasSum_single (f := fun n : ℕ =>
      if n = 0 then Function.Periodic.qParam N τ ^ n else 0) 0 fun n h => if_neg h, fun _ => rfl⟩
variable [Fact (1 < N)]
theorem mem_of_power_series_complex_lem {f : ℍ → ℂ} {A : ℕ} {φ : PowerSeries ℂ} (h : AuxNs1619 N A f φ) (c : ∀ n, φ.coeff n ∈ O) :
    (fun P : aux_sym_2504 => f P.τ) ∈ AuxNs4335 O N :=
  ⟨f, A, .mk fun n => ⟨_, c n⟩, by convert h; ext n; simp, fun _ => rfl⟩
theorem mem_of_complex_lem_152 {f : ℍ → ℂ} {A : ℕ} {β : ℕ → ℂ} (h : AuxNs6518 N A f β) (c : ∀ n, β n ∈ O) :
    (fun P : aux_sym_2504 => f P.τ) ∈ AuxNs4335 O N := mem_of_power_series_complex_lem (φ := .mk β) (fun τ => by simpa using h.2 τ) (by simpa using c)
theorem mem_of_complex_lem_21 {c : ℂ} (h : c ∈ O) : (fun _ : aux_sym_2504 => c) ∈ AuxNs4335 O N := by
  obtain ⟨f, A, φ, a, b⟩ := (AuxNs4335 O N).one_mem
  exact ⟨fun τ => c * f τ, A, .C ⟨c, h⟩ * φ, by simpa using a.aux_lem_188 c, fun P => by simp [← b]⟩
theorem poly_aeval_eq_of_complex_lem_8 {F : aux_sym_2504 → ℂ} (h : F ∈ AuxNs4335 O N) (inv : ∀ g P, F (aux_sym_47 g P) = F P) :
    ∃ H : O[X], ∀ P, F P = aeval (aux_sym_10519 P.τ) H := by
  obtain ⟨f, A, φ, a, b⟩ := h
  obtain ⟨H, -, -, e⟩ := aux_lem_1193 O ⊤ N A (fun n => φ.coeff n) f (zero_lt_one.trans Fact.out)
    (fun g τ => by obtain ⟨P, rfl⟩ := aux_eq_lem_2406 τ; rw [← b, ← inv g, b]; rfl) (fun _ => trivial) fun τ => by simpa using a τ
  exact ⟨H, fun P => (b P).trans (e _)⟩
def aux_decl_88 (P : aux_sym_2504) : ℂ := (2 * π) ^ 2 / P.u
variable (O N) in
def Hom (k : ℕ) (F : aux_sym_2504 → ℂ) : Prop := ∃ φ ∈ AuxNs4335 O N, F = φ * aux_decl_88 ^ k
theorem Hom.mul {k l : ℕ} {F G : aux_sym_2504 → ℂ} (a : Hom O N k F) (b : Hom O N l G) : Hom O N (k + l) (F * G) := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨ψ, b, rfl⟩ := b
  exact ⟨_, mul_mem a b, by ring⟩
theorem Hom.pow {k : ℕ} {F : aux_sym_2504 → ℂ} (a : Hom O N k F) (n : ℕ) : Hom O N (k * n) (F ^ n) := by
  obtain ⟨φ, a, rfl⟩ := a
  exact ⟨_, pow_mem a n, by ring⟩
theorem Hom.aux_sym_39 {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → aux_sym_2504 → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) :
    Hom O N k (∑ i ∈ s, F i) := by
  choose! φ a b using h
  exact ⟨_, sum_mem a, by rw [Finset.sum_mul]; exact Finset.sum_congr rfl b⟩
theorem Hom.coeff {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → aux_sym_2504 → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) (n : ℕ) :
    Hom O N (k * (s.card - n)) ((∏ i ∈ s, (X + C (F i))).coeff n) := by
  by_cases l : n ≤ s.card
  · rw [Finset.prod_X_add_C_coeff _ _ l]
    refine Hom.aux_sym_39 fun t ht => ?_
    obtain ⟨t1, t2⟩ := Finset.mem_powersetCard.1 ht
    choose! φ a b using h
    refine ⟨_, prod_mem fun i hi => a i (t1 hi), ?_⟩
    rw [Finset.prod_congr rfl fun i hi => b i (t1 hi), Finset.prod_mul_distrib, Finset.prod_const, t2, pow_mul]
  · refine ⟨0, zero_mem _, (coeff_eq_zero_of_natDegree_lt ((natDegree_prod_le _ _).trans_lt ?_)).trans (by simp)⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_lt (by simpa using l)
    compute_degree
theorem Hom.aux_sym_5695 {k : ℕ} {F : aux_sym_2504 → ℂ} (a : Hom O N (6 * k) F) : F ∈ AuxNs4335 O N := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨d, -, h⟩ := power_series_complex_eq_lem N (zero_lt_one.trans Fact.out)
  rw [pow_mul]
  refine mul_mem a (pow_mem ?_ k)
  convert mem_of_power_series_complex_lem (O := O) h (by simp) using 1
  funext P
  have : (π : ℂ) ≠ 0 := by simp
  rw [Pi.pow_apply, aux_decl_88, div_pow, P.aux_sym_8326, complex_eq_lem_548]; field_simp
theorem aux_lem_29171 : Hom O N 2 aux_sym_2504.c₄ := by
  obtain ⟨d, h⟩ := power_series_complex_exists_lem N (zero_lt_one.trans Fact.out)
  exact ⟨_, mem_of_power_series_complex_lem h (by simp), funext fun P => by simp only [aux_sym_2504.c₄, complex_eq_lem_166, Pi.mul_apply, Pi.pow_apply, aux_decl_88]; ring⟩
theorem aux_lem_10268 : Hom O N 3 aux_sym_2504.c₆ := by
  obtain ⟨d, h⟩ := power_series_complex_exists_lem_2 N (zero_lt_one.trans Fact.out)
  exact ⟨_, mem_of_power_series_complex_lem h (by simp), funext fun P => by simp only [aux_sym_2504.c₆, complex_eq_lem_381, Pi.mul_apply, Pi.pow_apply, aux_decl_88]; ring⟩
end
end AuxNs3512.A
