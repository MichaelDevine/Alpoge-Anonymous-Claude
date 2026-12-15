import Proofs.WittSubspace.WittSubspaceNs60HomogenizeSpecialize
import Proofs.MatrixLinear.ArtinGaloisNs2960AbsEq338
import Proofs.PolynomialRings.PolynomialRingsNs1992InjEq112
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.CombinatoricsGraph.FNormLe1184Part2
import Proofs.WittSubspace.Arithmetic2WittWittCoeffEqPart2
import Proofs.WittSubspace.FAuxFinPlaceIdealPart2

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

namespace ArtinGaloisNs1204
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem witt_subspace_mem_lem_182 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatrixLinearNs166 K n ι} (h : A ∈ IsSubmoduleAbsLePred p _ K ω x)
    (hxy : x ≤ y) :
    A ∈ IsSubmoduleAbsLePred p _ K ω y := supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hxy

theorem sum_prod_mem_lem_224 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatrixLinearNs166 K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ IsSubmoduleAbsLePred p _ K ω (d i)) : ∏ i ∈ s, A i ∈ IsSubmoduleAbsLePred p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_mem_lem_190 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod_mem_lem_110 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → MatrixLinearNs166 K n ι)
    (h : ∀ j, A j ∈ IsSubmoduleAbsLePred p _ K ω γ) : ∏ j, A j ∈ IsSubmoduleAbsLePred p _ K ω (a * γ) := by
  have := sum_prod_mem_lem_224 Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem matrix_linear_mem_of_submodule_lem_122 {ι : Type} {M : Submodule K (MatrixLinearNs166 K n ι)} {c c' : ℝ} {x y : MatrixLinearNs166 K n ι}
    (hx : x ∈ M * IsSubmoduleAbsLePred p _ K 1 c) (hy : y ∈ IsSubmoduleAbsLePred p _ K 1 c') : x * y ∈ M * IsSubmoduleAbsLePred p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (witt_subspace_mem_lem_190 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem artin_galois_le_lem_1672 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') :
    submoduleAbsDef_20 p K n b r * IsSubmoduleAbsLePred p _ K 1 c ≤ submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
      witt_subspace_mem_lem_182 h (by exact_mod_cast hb)))
    fun _ h => witt_subspace_mem_lem_182 h hc

def wittSubspaceDef_16 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, j), h⟩

def wittMvpolyPolyDef_44 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatrixLinearNs166 K n ι :=
  (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def wittCoeffPrimeDef (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_88 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittCoeffPrimeDef p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem artin_galois_ne_zero_lem_418 {ι : Type} (hn : 0 < n) (l : ι) : wittMvpolyPolyDef_44 p K n l ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 = (X (wittSubspaceDef_16 l 0 hn) : MatrixLinearNs166 K n ι) := dif_pos hn
  rw [wittMvpolyPolyDef_44, hu, X_pow_eq_monomial]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [val_iff_lem_160, wittSubspaceDef_16, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem coeff_eq_lem_712 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j) =
      (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j = X (wittSubspaceDef_16 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem prod_prop_of_witt_mvpoly_lem {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → MatrixLinearNs166 K n (α ⊕ β)) (g : MatrixLinearNs166 K n (α ⊕ β))
    (h : ∀ j, IsMvpolyPolyNeZeroPred8 p K n den num (P j - g * R j)) :
    IsMvpolyPolyNeZeroPred8 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
      Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem artin_galois_prop_of_witt_mvpoly_lem_8 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : MatrixLinearNs166 K n (α ⊕ β)} (a : ℕ) (h : IsMvpolyPolyNeZeroPred8 p K n den num (Y - Z)) :
    IsMvpolyPolyNeZeroPred8 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem artin_galois_prop_lem_2182 {α β : Type} (u : α) :
    coeffDef_60 p K n (β := β) u = pull p K n Sum.inl (wittMvpolyPolyDef_44 p K n u) := by
  rw [wittMvpolyPolyDef_44, map_pow, coeff_eq_lem_712]
  rfl

theorem artin_galois_prop_of_witt_mvpoly_lem_14 {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    coeffDef_64 p K n (β := β) den =
      pull p K n Sum.inl ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, coeffDef_64]
  congr 1
  have mvpoly_poly_coeff_eq_lem_106 : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K)) = wittMvpolyPolyDef_6 p K fun a =>
          threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [wittMvpolyPolyDef_6, comp_eval₂Hom, wittMvpolyPolyDef_6]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact coeff_eq_lem_712 a j
  rw [← mvpoly_poly_coeff_eq_lem_106, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem artin_galois_prop_of_witt_mvpoly_lem_20 {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : coeffDef_64 p K n (β := β) den ∈ IsSubmoduleAbsLePred p
    (fun _ : α ⊕ β => n) K 1 N := by
  have key : coeffDef_64 p K n (β := β) den =
      ((wittCoeffPrimeDef p n (MatrixLinearNs166 K n (α ⊕ β))).comp
          (wittMvpolyPolyDef_6 p K fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittMvpolyPolyDef_6, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittCoeffPrimeDef p n (MatrixLinearNs166 K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (MatrixLinearNs166 K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (MatrixLinearNs166 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, coeff_eq_of_witt_lem_88, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => abs_mem_lem_232 (artin_galois_ne_zero_lem_418 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end ArtinGaloisNs1204

end Arithmetic2.V.WittSubspaceNs60

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

section primePrimeDef_18
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def coeffDef_42 (m : ℕ) (l : ι) : ConvexMeasureNs106 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_eq_lem_88 (m : ℕ) (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 = X (coeffDef_42 m l) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem artin_galois_eq_lem_908 (m : ℕ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) = X (coeffDef_42 m l) ^ p ^ m := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, coeff_eq_lem_88, Nat.add_sub_cancel]

theorem artin_galois_eq_lem_3178 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * val_iff_lem_160 p (coeffDef_42 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, coeffDef_42, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_mem_lem_30 (m : ℕ) {κ : Type} (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => m + 1))
    (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ submoduleAbsDef_20 p K (m + 1) k r := by
  have hd : deg_ne_lem p (1 : κ → ℝ)
      (Finsupp.single (coeffDef_42 m i) (p ^ m)) = 1 := by
    rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
    exact artin_galois_eq_lem_3178 m 1 i
  have hs : ∀ a ∈ (X (coeffDef_42 m i) ^ p ^ m :
      CoreArithmeticNs16 K fun _ : κ => m + 1).support, a = Finsupp.single (coeffDef_42 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (coeffDef_42 m i) ^ p ^ m,
      Submodule.mem_inf.2 ⟨supp_iff_lem_72.2 fun a ha => ?_, supp_iff_lem_50.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (coeffDef_42 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem tot_deg_mem_of_mvpoly_poly_lem (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K F ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine supp_iff_lem_50.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_12
    (f := fun l => coeffDef_42 m l) (e := fun _ => p ^ m)
    (fun l => artin_galois_eq_lem_908 m l) hb
  have hw : deg_ne_lem p τ (PolynomialRingsNs1992.up (fun l => coeffDef_42 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialRingsNs1992.witt_subspace_eq_lem_2628 (fun l => artin_galois_eq_lem_3178 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end primePrimeDef_18

section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittCoeffDef_6 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_68 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittCoeffDef_6 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eq_of_mvpoly_lem_24 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittCoeffDef_6 (CoreArithmeticNs16 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y l)) P) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (rename y (map (wittCoeffDef_6 K m) P)) := by
  have h : (wittCoeffDef_6 (CoreArithmeticNs16 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y l)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K).toRingHom.comp
          ((rename y).toRingHom.comp (map (wittCoeffDef_6 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, coeff_eq_of_witt_lem_68,
          WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, IsPolynomialRingsExistsPred102, aeval_C,
            MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', coeff_eq_of_witt_lem_68, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, IsPolynomialRingsExistsPred102, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem artin_galois_prop_of_witt_mvpoly_lem_10 {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    coeffDef_64 p K (m + 1) (β := β) den = IsPolynomialRingsExistsPred102 p _ K (rename Sum.inl (map (wittCoeffDef_6 K m) den)) := by
  rw [← witt_eq_of_mvpoly_lem_24 m Sum.inl den, coeff_eq_of_witt_lem_68, coeffDef_64, wittMvpolyPolyDef_6, MvPolynomial.algebraMap_eq,
      Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem witt_mvpoly_poly_le_lem_4 {α β : Type} (n : ℕ) (a : α) : coeffDef_60 p K n (β := β) a =
    IsPolynomialRingsExistsPred102 p _ K (X (.inl a)) := by
  rw [coeffDef_60, IsPolynomialRingsExistsPred102, aeval_X]

theorem witt_mem_of_mvpoly_lem {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k)
    (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (rename (y q) (map (wittCoeffDef_6 K m) (Rel q))) ∈
      submoduleAbsDef_20 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y q l))
            (Rel q)) := by
  rw [← witt_eq_of_mvpoly_lem_24, coeff_eq_of_witt_lem_68]
  exact coeff_mem_lem_30 m _ k q hk

theorem tot_deg_le_of_mvpoly_poly_lem_326 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem witt_subspace_mem_lem_518 {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p _ K τ (τ l) := by
  have h := tot_deg_mem_of_mvpoly_poly_lem (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_mvpoly_poly_eq_lem_46 {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem witt_eq_lem_182 {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (threeSiteGhzOrWittVar p (fun _ : σ => n) K l) =
        threeSiteGhzOrWittVar p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (threeSiteGhzOrWittVar p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact ideal_eq_lem_354 _ _
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem witt_eq_of_mvpoly_lem {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, witt_mvpoly_poly_eq_lem_46]
  · funext l
    exact witt_eq_lem_182 n e (y l)
end pull

section coreArithmeticDef_2934
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem matrix_linear_mem_of_mvpoly_poly_lem_128 {M : Submodule K (CoreArithmeticNs16 K dep)} {x y : CoreArithmeticNs16 K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ IsSubmoduleAbsLePred p dep K 1 c)
    (hy : y ∈ IsSubmoduleAbsLePred p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
        x ^ E - y ^ E ∈ M * IsSubmoduleAbsLePred p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine matrix_linear_le_lem_2256 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hx i) (abs_mem_lem_232 hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

end coreArithmeticDef_2934

end Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4

end

end

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F AbcStatement

theorem witt_subspace_le_lem_990 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ logHeightFinrankDef_2 x := by
  have h := finrank_lt_lem_66 F x 1 one_ne_zero
  have h_mem_hyp_2074 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : logNorm (1 : 𝓞 F) = 0 := by simp [logNorm]
  rw [h_mem_hyp_2074, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * logHeightFinrankDef_2 x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold logHeightFinrankDef_2
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (inf_place_le_lem_18 w _))
  rw [← Finset.sum_mul, inf_place_finrank_le_of_sum_lem_2] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * logHeightFinrankDef_2 x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem witt_subspace_eq_lem_1250 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    artinGaloisDef (Algebra.norm ℤ x) = logNorm x := by
  unfold artinGaloisDef logNorm
  rw [max_eq_right (CombinatoricsGraphNs386.abs_ne_zero_lem_222 x hx)]

theorem finrank_lt_lem_84 : InfPlaceFinrankLogStruct4 := by
  intro F _ _
  refine ⟨discr_abs_le_lem_4, fun x y => ?_⟩
  obtain ⟨hmul, matrix_linear_le_lem_250, hneg, hnn, log_height_le_lem_26, hnorm, -, hint⟩ := combinatorics_graph_eq_lem_1352 F x y
  refine ⟨hmul, matrix_linear_le_lem_250, hneg, hnn, log_height_le_lem_26, witt_subspace_le_lem_990 x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * logHeightFinrankDef_2 (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [artinGaloisDef] using this
    · rw [witt_subspace_eq_lem_1250 x hx]
      exact (hnorm hx).2
  · intro hx
    rw [witt_subspace_eq_lem_1250 x hx, inf_place_log_eq_of_sum_lem_2 x hx]
  · intro L hL
    refine ⟨fun h w => ?_, witt_subspace_le_of_inf_place_exp_lem_12 hL⟩
    have h1 : w (x : F) ≤ Real.exp (logHeightFinrankDef_2 x) := by
      unfold logHeightFinrankDef_2
      rw [Real.exp_log (by positivity)]
      exact (inf_place_le_lem_18 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

end Arithmetic2.V.WittSubspaceNs60

end
