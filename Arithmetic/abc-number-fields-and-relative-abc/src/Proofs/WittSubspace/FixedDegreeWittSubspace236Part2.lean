import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe
import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

variable {p : ℕ} [Fact p.Prime]

private def wittSubspaceDef_236 {ι ι' : Type} (n : ℕ) (f : ι → ι') (v : ConvexMeasureNs106 fun _ : ι => n) :
    ConvexMeasureNs106 fun _ : ι' => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

private theorem inj_prop_lem_110 {ι ι' : Type} (n : ℕ) {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (wittSubspaceDef_236 n f) := by
  rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
  have h' := congrArg Subtype.val h
  simp only [wittSubspaceDef_236, Prod.mk.injEq] at h'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf h'.1, h'.2⟩

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_11036 {ι ι' : Type} (n : ℕ) (f : ι → ι') (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 (Finsupp.mapDomain (wittSubspaceDef_236 n f) a) = deg_ne_lem p 1 a := by
  simp only [deg_ne_lem, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

omit [Fact p.Prime] in
private theorem witt_subspace_le_of_inj_lem (K : Type) [Field K] (n : ℕ) {κ κ' S : Type} [CommRing S]
    [Algebra K S] (f : κ → κ') (hf : Function.Injective f) (r : ArtinGaloisNs1088 p κ S) (r' : ArtinGaloisNs1088 p κ' S)
    (h : ∀ i, r' (f i) = r i) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 a ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 b).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (IsSubmoduleAbsLePred4 p (fun _ : κ' => n) K 1 a' ⊓ IsSubmoduleAbsLePred p (fun _ : κ' => n) K 1 b').map
        (ev K (fun _ : κ' => n) r').toLinearMap := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  have hsupp := support_rename_of_injective (f := wittSubspaceDef_236 n f) (p := P) (inj_prop_lem_110 n hf)
  obtain ⟨h1, h2⟩ := hP
  refine ⟨rename (wittSubspaceDef_236 n f) P, ⟨?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, IsSubmoduleAbsLePred4, mem_restrictSupport_iff] at h1 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h_step_hyp_19634 := h1 he
    simp only [Set.mem_ofPred_eq, matrix_linear_eq_lem_11036] at h_step_hyp_19634 ⊢
    exact ha.trans h_step_hyp_19634
  · simp only [SetLike.mem_coe, IsSubmoduleAbsLePred, mem_restrictSupport_iff] at h2 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have h_step_hyp_2120 := h2 he
    simp only [Set.mem_ofPred_eq, matrix_linear_eq_lem_11036] at h_step_hyp_2120 ⊢
    exact h_step_hyp_2120.trans hb
  · simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
    exact congrArg (fun g => aeval g P) (funext fun v => by simp [wittSubspaceDef_236, h])

section CoreArithmeticNs2844
variable {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

private theorem witt_subspace_le_of_witt_lem_6 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (w : η → WittVector p S) (a b : ℝ) :
    wittSubmoduleWittDef_2 p K n w a * wittSubmoduleWittDef_2 p K n w b ≤ wittSubmoduleWittDef_2 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (val_fld_5846 p K n η S w).2.2.1 a b _ _ hy hz

private theorem witt_subspace_mem_of_submodule_lem_32 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (w : η → WittVector p S)
    (M : Submodule K S) {a b : ℝ} {y z : S} (hy : y ∈ M * wittSubmoduleWittDef_2 p K n w a)
    (hz : z ∈ wittSubmoduleWittDef_2 p K n w b) : z * y ∈ M * wittSubmoduleWittDef_2 p K n w (a + b) := by
  have h1 : z * y ∈ wittSubmoduleWittDef_2 p K n w b * (M * wittSubmoduleWittDef_2 p K n w a) := Submodule.mul_mem_mul hz hy
  rw [mul_left_comm] at h1
  have h2 : wittSubmoduleWittDef_2 p K n w b * wittSubmoduleWittDef_2 p K n w a ≤ wittSubmoduleWittDef_2 p K n w (a + b) := by
    rw [add_comm a b]
    exact witt_subspace_le_of_witt_lem_6 val_fld_5846 w b a
  exact mul_le_mul' le_rfl h2 h1

private theorem witt_subspace_le_of_witt_submodule_lem_2 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (w : η → WittVector p S)
    {M M' : Submodule K S} {a b : ℝ} (hM : M ≤ M') (hab : a ≤ b) :
    M * wittSubmoduleWittDef_2 p K n w a ≤ M' * wittSubmoduleWittDef_2 p K n w b :=
  mul_le_mul' hM ((val_fld_5846 p K n η S w).1 hab)

private theorem witt_subspace_prop_of_witt_lem_82 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c c' : ℝ}
    (hc : c ≤ c') {a : WittVector p S} (ha : ArtinGaloisNs544 p K n w c a) : ArtinGaloisNs544 p K n w c' a := by
  intro j hj
  refine (val_fld_5846 p K n η S w).1 ?_ (ha j hj)
  gcongr

private theorem witt_prop_lem_16 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (w : η → WittVector p S) (b : WittVector p K) :
    ArtinGaloisNs544 p K n w 0 (WittVector.map (algebraMap K S) b) := by
  intro j _
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (val_fld_5846 p K n η S w).2.1

private theorem witt_subspace_prop_of_witt_lem_78 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (w : η → WittVector p S) {c : ℕ}
    {a : WittVector p S} (ha : ArtinGaloisNs544 p K n w c a) (e : ℕ) :
    ArtinGaloisNs544 p K n w (e * c : ℕ) (a ^ e) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := val_fld_5846 p K n η S w
  induction e with
  | zero => simpa using hint 1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * c = e * c + c by ring]
    exact hmul _ _ _ _ ih ha

private theorem witt_subspace_prop_of_witt_mvpoly_lem_4 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (w : η → WittVector p S) {ι : Type}
    {c d : ℕ} (x : ι → WittVector p S) (hx : ∀ l, ArtinGaloisNs544 p K n w c (x l))
    (f : MvPolynomial ι (WittVector p K)) (hf : f.totalDegree ≤ d) :
    ArtinGaloisNs544 p K n w (d * c : ℕ) (wittMvpolyPolyDef_6 p K x f) := by
  classical
  obtain ⟨-, -, -, -, hint, matrix_linear_le_lem_250, hmul, -⟩ := val_fld_5846 p K n η S w
  have witt_subspace_eq_zero_lem_174 : ArtinGaloisNs544 p K n w (d * c : ℕ) 0 :=
    witt_subspace_prop_of_witt_lem_82 val_fld_5846 w (by positivity) (by simpa using hint 0)
  rw [wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (ArtinGaloisNs544 p K n w (d * c : ℕ)) (fun a b ha hb => (matrix_linear_le_lem_250 _ a b ha hb).1)
    witt_subspace_eq_zero_lem_174 fun s hs => ?_
  have key : ∀ t : Finset ι, ArtinGaloisNs544 p K n w ((∑ i ∈ t, s i) * c : ℕ) (∏ i ∈ t, x i ^ s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hint 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
      exact hmul _ _ _ _ (witt_subspace_prop_of_witt_lem_78 val_fld_5846 w (hx a) (s a)) ih
  have h1 := hmul 0 _ _ _ (by simpa using witt_prop_lem_16 val_fld_5846 w (f.coeff s)) (key s.support)
  refine witt_subspace_prop_of_witt_lem_82 val_fld_5846 w ?_ h1
  have hs' : (∑ i ∈ s.support, s i) ≤ d := (le_totalDegree hs).trans hf
  have : (∑ i ∈ s.support, s i) * c ≤ d * c := Nat.mul_le_mul_right c hs'
  exact_mod_cast (by omega : 0 + (∑ i ∈ s.support, s i) * c ≤ d * c)

end CoreArithmeticNs2844

omit [Fact p.Prime] in
private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_6 {σ R : Type} [CommRing R] (P : MvPolynomial σ R) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _)
    |>.trans' (Finset.sum_le_sum fun j _ => by simp)

omit [Fact p.Prime] in
private theorem sum_le_lem_1290 {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) : 2 * ∑ a, absDef_436 p I a ≤ index p m Γ I := by
  simp only [absDef_436, index, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hj : v.1.2 < m + 1 := v.2
  have h2 : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := by gcongr

omit [Fact p.Prime] in
private theorem supp_coeff_sum_mem_lem_8 {m : ℕ} {ι κ S : Type} [CommRing S]
    (y : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : κ => m + 1)) (P : CoreArithmeticNs16 S fun _ : ι => m + 1)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    (ev S (fun _ : ι => m + 1) y P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S (fun _ : ι => m + 1) y (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  have h : monomial I' (P.coeff I') = P.coeff I' • monomial I' (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

private theorem witt_subspace_le_lem_898 (c k : ℕ) :
    (c + k + 2) ^ 6 + (k * c + c) * k + (c + k + 2) ^ 4 ≤ (c + k + 2) ^ 10 := by
  set N := c + k + 2 with hN
  have h2 : 2 ≤ N := by omega
  have e1 : (k * c + c) * k ≤ N ^ 6 := by
    have : (k * c + c) * k = (k + 1) * c * k := by ring
    rw [this]
    calc (k + 1) * c * k ≤ N * N * N := by gcongr <;> omega
      _ = N ^ 3 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have matrix_linear_eq_lem_9940 : 3 * N ^ 6 ≤ N ^ 10 := by
    have : 3 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
    calc 3 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ this
      _ = N ^ 10 := by ring
  omega

private theorem witt_subspace_le_lem_1004 {q θ t k a b u i s : ℕ} (hq : 0 < q) (abs_exists_of_submodule_lem_2 : t ≤ k)
    (hab : a + b ≤ i + s + u)
    (hi : i < (θ + 1) * q) (hs : s + 3 * q ≤ t * q) :
    q ≤ u ∨ (b + q ≤ t * q ∧ a ≤ (θ + k + 1) * q) ∨ a < θ * q := by
  have hk : t * q ≤ k * q := Nat.mul_le_mul_right q abs_exists_of_submodule_lem_2
  have e1 : (θ + 1) * q = θ * q + q := by ring
  have e2 : (θ + k + 1) * q = θ * q + k * q + q := by ring
  rw [e1] at hi
  rw [e2]
  omega

theorem witt_subspace_lt_lem_192 : IsWittSubspaceEqPred386 := by
  intro val_fld_5846 hB hT hS p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v A w 𝔅 I hΓ hk abs_exists_of_submodule_lem_2
    hρ hQ hxv hg polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_30152 hI hA
  have polynomial_rings_eq_lem_1442 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have h_step_hyp_16228 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast polynomial_rings_eq_lem_1442
  rw [hT p m Γ θ k ((c + k + 2) ^ 4) K S σ ν κ η ρ Q x g v w I hΓ hk hρ hQ hg hI,
    supp_coeff_sum_mem_lem_8]
  refine Submodule.sum_mem _ fun I' _ => ?_
  have hsub := hS p m Γ θ c k K S σ ν κ η ρ x v A w I' I hΓ hk hρ hxv hI
  obtain ⟨-, -, -, -, hint, matrix_linear_le_lem_250, hmul, h_step_hyp_21978⟩ := val_fld_5846 p K (m + 1) η S w
  have hτ : ∀ i, ArtinGaloisNs544 p K (m + 1) w ((k * c + c : ℕ) : ℝ) (wittMvpolyDef_48 p ρ x v A i) := by
    intro i
    unfold wittMvpolyDef_48
    refine Finset.sum_induction _ (ArtinGaloisNs544 p K (m + 1) w ((k * c + c : ℕ) : ℝ))
      (fun a b ha hb => (matrix_linear_le_lem_250 _ a b ha hb).1)
      (witt_subspace_prop_of_witt_lem_82 val_fld_5846 w (by positivity) (by simpa using hint 0)) fun l _ => ?_
    exact hmul (k * c) c _ _ (witt_subspace_prop_of_witt_mvpoly_lem_4 val_fld_5846 w x (fun l => (hxv l).1) _
      ((deriv_tot_deg_le_of_mvpoly_poly_lem_6 _ _).trans (hρ i.1))) ((hxv l).2 i.2)
  have h_eq_hyp_9288 := sum_le_lem_1290 (p := p) hΓ I
  have hsplit := Finset.sum_compl_add_sum A (fun a => absDef_436 p I a)
  have h_le_hyp_12946 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have e1 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have e2 : (θ + k + 1) * p ^ m = θ * p ^ m + k * p ^ m + p ^ m := by ring
  have h_eq_hyp_4688 : ((c + k + 2) ^ 6 : ℕ) + ((k * c + c) * k : ℕ) + ((c + k + 2) ^ 4 : ℕ) ≤
      ((c + k + 2) ^ 10 : ℕ) := witt_subspace_le_lem_898 c k
  have h_step_hyp_58614 : (((c + k + 2) ^ 6 : ℕ) : ℝ) + ((k * c + c : ℕ) : ℝ) * k +
      (((c + k + 2) ^ 4 : ℕ) : ℝ) ≤ (((c + k + 2) ^ 10 : ℕ) : ℝ) := by exact_mod_cast h_eq_hyp_4688
  rw [← LinearMap.mulLeft_apply (R := K) (A := S), ← Submodule.mem_comap]
  refine SetLike.le_def.mp (iSup₂_le fun U hU => ?_) hsub
  intro e he
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
  obtain ⟨val_fld_4958, polynomial_rings_le_lem_644⟩ := hU
  have h_step_hyp_25466 : U ≤ k * p ^ m := by omega
  have h_le_hyp_9320 : (U : ℝ) / (p : ℝ) ^ m ≤ k := by
    rw [div_le_iff₀ h_step_hyp_16228]
    exact_mod_cast h_step_hyp_25466
  have h_mem_hyp_1968 : e ∈ wittSubmoduleWittDef_2 p K (m + 1) w (((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) +
      (((c + k + 2) ^ 4 : ℕ) : ℝ)) := by
    refine (mul_le_mul' ?_ le_rfl |>.trans (witt_subspace_le_of_witt_lem_6 val_fld_5846 w _ _)) he
    exact (Submodule.map_mono inf_le_right).trans (h_step_hyp_21978 _ _ _ _ hτ)
  have h_step_hyp_40914 : ((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) ≤ ((k * c + c : ℕ) : ℝ) * k :=
    mul_le_mul_of_nonneg_left h_le_hyp_9320 (by positivity)
  rcases witt_subspace_le_lem_1004 polynomial_rings_eq_lem_1442 abs_exists_of_submodule_lem_2 val_fld_4958 hI hA with h1 | ⟨h2, h3⟩ | h3
  ·
    have h_le_hyp_274 : index p m Γ I' ≤ (θ + k + 1) * p ^ m := by omega
    have hc := hB p m Γ θ c k ((θ + k + 1) * p ^ m) K S σ ν η ρ Q x g w I' hΓ hk hQ
      (fun l => (hxv l).1) hg h_le_hyp_274
    have matrix_linear_eq_zero_lem_1192 : e ∈ submodulePrimeDef_6 p K (m + 1) k (fun i : ν × Option A =>
        i.2.elim (wittMvpolyPolyDef_6 p K x (ρ i.1)) fun a => ∑ l, wittMvpolyPolyDef_6 p K x (pderiv l (ρ i.1)) * v l a) *
        wittSubmoduleWittDef_2 p K (m + 1) w (((c + k + 2) ^ 4 : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun i : ν × A => (i.1, (some i.2 : Option A))) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [h.1, h.2]
      have h_le_hyp_15392 : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) ^ m := by
        rw [le_div_iff₀ h_step_hyp_16228, one_mul]
        exact_mod_cast h1
      have hle : submoduleWittMvpolyDef_2 p m ρ x v A U ≤ submodulePrimeDef_6 p K (m + 1) k (fun i : ν × Option A =>
          i.2.elim (wittMvpolyPolyDef_6 p K x (ρ i.1)) fun a =>
            ∑ l, wittMvpolyPolyDef_6 p K x (pderiv l (ρ i.1)) * v l a) := by
        unfold submoduleWittMvpolyDef_2 submodulePrimeDef_6
        exact witt_subspace_le_of_inj_lem K (m + 1) _ hinj (wittMvpolyDef_48 p ρ x v A) _
          (fun i => by simp [wittMvpolyDef_48]) h_le_hyp_15392 h_le_hyp_9320
      exact witt_subspace_le_of_witt_submodule_lem_2 val_fld_5846 w hle le_rfl he
    have := witt_subspace_mem_of_submodule_lem_32 val_fld_5846 w _ matrix_linear_eq_zero_lem_1192 hc
    refine witt_subspace_le_of_witt_submodule_lem_2 val_fld_5846 w le_sup_right ?_ this
    have h0 : (0 : ℝ) ≤ ((k * c + c : ℕ) : ℝ) * k := by positivity
    linarith
  ·
    have hc := h_step_hyp_30152 I' h3 h2
    have := witt_subspace_mem_of_submodule_lem_32 val_fld_5846 w _ hc h_mem_hyp_1968
    rw [mul_comm e] at this
    refine witt_subspace_le_of_witt_submodule_lem_2 val_fld_5846 w ?_ ?_ this
    · refine le_trans ?_ le_sup_right
      exact witt_subspace_le_of_inj_lem K (m + 1) (fun i : ν => (i, (none : Option A)))
        (fun i j h => (Prod.mk.inj h).1) _ _ (fun i => by simp) le_rfl le_rfl
    · linarith
  ·
    have hc := polynomial_rings_le_of_mvpoly_poly_lem_152 I' h3
    have := witt_subspace_mem_of_submodule_lem_32 val_fld_5846 w _ hc h_mem_hyp_1968
    rw [mul_comm e] at this
    exact witt_subspace_le_of_witt_submodule_lem_2 val_fld_5846 w le_sup_left (by linarith) this

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace MatrixLinearNs560

theorem sum_eq_lem_1752 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : CombinatoricsGraphNs4 dep) :
    ∑ l, absDef_436 p b l = Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) b := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem sum_le_lem_1406 {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, absDef_436 p I l ≤ index p m Γ I := by
  rw [sum_eq_lem_1752]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem matrix_linear_prop_of_sum_lem_6 {s r : ℕ} {φ : Type} (P : WittSubspaceNs422 s r φ) {p m W T θ g : ℕ}
    (hnum : P.CoreArithmeticNs2644 W T θ g)
    (I : CombinatoricsGraphNs4 fun _ : Fin (s + r) => m + 1) (hN : ∑ k, absDef_436 p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.WittSubspaceNs516 p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold WittSubspaceNs422.WittSubspaceNs516
  by_cases h1 : ∃ k, T * p ^ m ≤ absDef_436 p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val,
      absDef_436 p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have h_step_hyp_53834 : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← h_step_hyp_53834, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, absDef_436 p I k + ∑ k ∈ U, absDef_436 p I k = ∑ k, absDef_436 p I k := by
    rw [h_step_hyp_53834, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (absDef_436 p I k : ℤ)) with h_step_hyp_53260
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (absDef_436 p I k : ℤ) := by
    rw [h_step_hyp_53260, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have h_le_hyp_540 : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, absDef_436 p I k : ℕ) : ℤ) + ((∑ k ∈ U, absDef_436 p I k : ℕ) : ℤ) =
        ((∑ k, absDef_436 p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, absDef_436 p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have matrix_linear_eq_lem_9940 : ((∑ k, absDef_436 p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by
      push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by
      push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 matrix_linear_eq_lem_9940
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * absDef_436 p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k,
          (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := by
          rw [h_step_hyp_53260, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (absDef_436 p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have polynomial_rings_eq_lem_1442 : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left h_le_hyp_540 ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) polynomial_rings_eq_lem_1442
  zify
  push_cast at hG' hsum polynomial_rings_le_of_mvpoly_poly_lem_152 ⊢
  rw [hsum]
  linarith

theorem sum_le_lem_378 {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = wittSubspaceDef_514 m D n) (hθ : θ' ≤ wittSubspaceDef_168 m D n) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, absDef_436 p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, wittSubspaceDef_514, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : wittSubspaceDef_168 m D n = Γ * (E + 1) := by rw [wittSubspaceDef_168, hΓ]
      omega
    have h_step_hyp_63162 : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, wittSubspaceDef_514]
    rw [hG]
    refine h0.trans ?_
    rw [h_step_hyp_63162]
    nlinarith
  have h1 := sum_le_lem_1406 (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, absDef_436 p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, absDef_436 p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem matrix_linear_le_lem_1804 {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2)
      (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end MatrixLinearNs560

open MatrixLinearNs560 in
theorem matrix_linear_le_lem_1984 : MatrixLinearNs560 := by
  intro val_fld_5846 h_ne_zero_hyp_538 h_step_hyp_18290 h_le_hyp_4372 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk
      h_step_hyp_14332 I hI
  have hjs : P.j₁ ≤ s := hC.matrix_linear_le_lem_2140.2.1
  obtain ⟨M, -, h_step_hyp_39844, h_step_hyp_40764⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have h_step_hyp_55712 : P.matrixDef_68 z P.j₁ * M = 1 := h_step_hyp_39844
  have h_le_hyp_11218 : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, wittSubspaceDef_514]; omega
  obtain ⟨abelianHeightsDef_240, h_ne_zero_hyp_806, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_ne_zero_hyp_538 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have h_coeff_eq_hyp_48 : (shift p m z.x Q).coeff I = (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z P.j₁ * M) Q).coeff I := by
    rw [h_step_hyp_55712, h_step_hyp_18290]
  rw [h_coeff_eq_hyp_48, (matrix_linear_eq_of_mvpoly_poly_lem_12 S M I).1 _ z.x (P.matrixDef_68 z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : abelianHeightsDef_240 I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := h_ne_zero_hyp_806 I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (mvpolyPolyDerivDef_50 p m z.x (P.matrixDef_68 z P.j₁) Q).coeff I' ∈ 𝔅 :=
    h_step_hyp_14332 ⟨I', hI', matrix_linear_prop_of_sum_lem_6 P hC.matrix_linear_le_lem_2140 I' (sum_le_lem_378 hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have h_sum_le_hyp_118 : ∑ l, absDef_436 p I l ≤ (θ' + 1) * p ^ m := by
    have := sum_le_lem_1406 (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : abelianHeightsDef_240 I' I ∈ IsSubmoduleAbsLePred p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine h_le_hyp_4372 p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (abelianHeightsDef_240 I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, h_step_hyp_57022, -⟩ := h_ne_zero_hyp_806 I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [h_step_hyp_57022] using h_sum_le_hyp_118
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (abelianHeightsDef_240 I' I) ∈
      wittSubmoduleWittDef_2 p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (val_fld_5846 p K (m + 1) η S w).2.2.2.2.2.2.2 _
      (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => h_step_hyp_40764 q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast matrix_linear_le_lem_1804 (by omega)
  exact Submodule.mul_mem_mul hmem ((val_fld_5846 p K (m + 1) η S w).1 hle hJ2)

end Arithmetic2.FixedDegree

end
