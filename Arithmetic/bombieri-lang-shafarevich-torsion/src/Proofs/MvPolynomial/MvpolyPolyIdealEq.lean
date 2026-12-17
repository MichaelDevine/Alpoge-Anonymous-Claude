import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap2
import Proofs.Derivation.DerivationMvpolySubmoduleLe2
import Proofs.MvPolynomial.MvpolyPolyFinrank7
import Proofs.MvPolynomial.MvpolyMatrixDet40
import Proofs.MvPolynomial.MvpolyCardCoeff2
set_option autoImplicit false

namespace AuxNs6005.AuxNs4481
end AuxNs6005.AuxNs4481
namespace AuxNs3345.AuxNs4481
open AuxNs6005 AuxNs6005.AuxNs4481
variable [AuxNs51]
open MvPolynomial aux_sym_10583 AuxNs AuxNs3482 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs333 AuxNs3345.M Sum
open AuxNs5267 (AuxStruct153)
open AuxNs3482.C (aux_sym_7649)
open AuxNs3482.B.Z (aux_sym_5461 aux_lem_8377 aux_sym_768 aux_sym_8407 aux_lem_2348 aux_lem_31030)
open Fintype (card)
attribute [local irreducible] AuxNs3482.aux_sym_8248
variable {M κ δ k G : ℕ} {D : aux_sym_9860 M κ δ}
theorem aeval_eq_lem_94 {K B : Type} [Field K] [CommRing B] [Algebra K B] (z : Fin (κ + 2) → B) (h : z 0 = 1) (P : AuxStruct153 (κ + 1) K) :
    aeval (fun i : Fin (κ + 1) => z i.succ) (aux_sym_1602 P) = aeval z P := by
  rw [aux_sym_1602, aeval_bind₁]
  exact congrArg (aeval · P) (funext (Fin.cases (by simp [h]) fun i => by simp))
theorem aux_sym_376 (fr : AuxNs3345.M.auxDef_12162) (o : D.AuxNs149 k G) {τ : Type} [Fintype τ] (i : Fin (M + 1)) (f : τ → Fin (M + 1)) : ∃ (ι : Type) (_ : Fintype ι)
    (Y : ι → MvPolynomial ((aux_sym_7787 ⊕ τ) ⊕ Fin (M + 2)) ℤ), (∀ l, aux_sym_388 ((k + 2) ^ (M + 3)) (Y l)) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (a : τ → Ω), mvpolyAevalDef_79 Y (Sum.elim (algebraMap aux_sym_7787 Ω) a) ↔
        ∃ z : Fin (M + 1) → Ω, (∀ P ∈ D.I, aeval z P = 0) ∧ z i = 1 ∧ z ∘ f = a := by
  obtain ⟨s, s1, s2⟩ := aux_sym_23 (I := D.I) (S := {P | P ∈ D.I ∧ P.totalDegree ≤ k}) fun x h => o.cut x fun P a b => h P ⟨a, b⟩
  choose u hu using fun P : s => (fr aux_sym_7787 M k).2.2.1 P (s1 P.2).2
  choose R r1 r2 using fun P : s => AuxNs3482.C.AuxNs1804.aux_sym_68.aux_sym_7649 (γ := aux_sym_7787 ⊕ τ) (inl ∘ u P)
  have t : 2 ≤ (k + 2) ^ (M + 3) := le_add_self.trans (Nat.le_self_pow (by omega) _)
  refine ⟨s ⊕ Option (Option τ), inferInstance, Sum.elim (fun P => rename Sum.swap (R P)) fun o => o.elim (X (inr 0) - 1) fun o =>
    o.elim (X (inr i.succ) - 1) fun t => X (inr (f t).succ) - X (inl (inr t)), ?_, fun Ω _ _ a => ?_⟩
  · rintro (P | _ | _ | j)
    exacts [aux_lem_31030 (r1 P) _, aux_lem_8377 (aux_lem_2348 (aux_sym_768 _) aux_sym_8407) t, aux_lem_8377 (aux_lem_2348 (aux_sym_768 _) aux_sym_8407) t, aux_lem_8377 (aux_lem_2348 (aux_sym_768 _) (aux_sym_768 _)) t]
  have e : ∀ (z : Fin (M + 2) → Ω) (P : s), z 0 = 1 → aeval (Sum.elim (Sum.elim (algebraMap aux_sym_7787 Ω) a) z) (rename Sum.swap (R P)) =
      aeval (fun i : Fin (M + 1) => z i.succ) P.1 := fun z P h => by
    have := congrArg (eval z) ((((fr aux_sym_7787 (M + 1) k).1 (u P)).2 Ω (algebraMap aux_sym_7787 Ω)).trans (r2 P Ω (Sum.elim (algebraMap aux_sym_7787 Ω) a)))
    rw [eval_map, ← aeval_def, aux_sym_5461] at this
    rw [← hu P, aeval_eq_lem_94 z h, this, aeval_rename]
    exact congrArg (aeval · _) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩))
  constructor
  · rintro ⟨z, h⟩
    have h0 : z 0 = 1 := by simpa [sub_eq_zero] using h (inr none)
    exact ⟨fun i => z i.succ, s2 Ω _ fun P m => (e z ⟨P, m⟩ h0).symm.trans (h (inl ⟨P, m⟩)),
      by simpa [sub_eq_zero] using h (inr (some none)), funext fun t => by simpa [sub_eq_zero] using h (inr (some (some t)))⟩
  · rintro ⟨z, h, h1, rfl⟩
    refine ⟨Fin.cons 1 z, ?_⟩
    rintro (P | _ | _ | j)
    · exact (e _ P rfl).trans (h _ (s1 P.2).1)
    all_goals simp [h1]

theorem aux_decl_187 (fr : AuxNs3345.M.auxDef_12162) : auxDef_144 := fun M κ δ D k G o => by
  obtain ⟨L, _, _, _, ξ, hξ⟩ := aux_sym_10583.D.aux_sym_296 D.prime
  have m : ∀ P, aeval ξ P = 0 ↔ P ∈ D.I := fun P => hξ ▸ Iff.rfl
  obtain ⟨e, he⟩ := (aux_decl_210 (B := L) D.prime D.hom D.dim).1
  have x0 : ξ (e 0) ≠ 0 := fun z => X_ne_zero 0 (he _ ((m _).1 (by rw [rename_X, aeval_X, z])))
  obtain ⟨x, x1, hx⟩ : ∃ x : Fin (M + 1) → L, x (e 0) = 1 ∧ ∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I) :=
    ⟨(ξ (e 0))⁻¹ • ξ, inv_mul_cancel₀ x0, fun P n h => by rw [aux_sym_226 h, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero x0)), m]⟩
  have l := o.le
  have t := D.two
  have c := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin, Fintype.card_fin] at c
  have a : ∀ {b}, b ≤ k + 3 → Le 0 (T 0 k) b := fun h => .aux_decl_256 (h.trans ((Nat.add_le_add_left (by norm_num) k).trans (aux_le_lem_8309 0 _)))
  refine ⟨L, inferInstance, inferInstance, x, e, hx, he, x1, algebraicIndependent_iff.2 fun P h => ?_, ?_, fun i => ?_⟩
  · obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_6613 (rename Fin.succ P) 0
    have := aux_sym_1492 _ (Fin.cons 1 X : Fin (κ + 1) → MvPolynomial (Fin κ) aux_sym_7787) rfl
    rw [he Q ((hx _ _ aux_sym_1323.rename_isHomogeneous).1 (by rw [aeval_rename, aux_sym_1492 L _ x1, aeval_rename]; exact h)), map_zero, aeval_rename] at this
    exact (aeval_X_left_apply P).symm.trans this.symm
  · rw [Fintype.card_fin, Fintype.card_fin]
    exact aux_decl_769 1 0 ((a (by omega)).add (a (by omega)))
  obtain ⟨ι, _, Y, aux_sym_2778, y2⟩ := aux_sym_376 fr o (e 0) fun t : Option (Fin κ) => t.elim i fun j => e j.succ
  obtain ⟨Ω, _, _, _, b, hb⟩ := aux_sym_10583.D.aux_sym_296 (ι := Option (Fin κ)) (k := aux_sym_7787) Ideal.isPrime_bot
  have ib : AlgebraicIndependent aux_sym_7787 b := algebraicIndependent_iff.2 fun P h => hb.le h
  have := AuxNs3482.C.aux_sym_8438 Ω
  have := AuxNs3482.C.aux_sym_8438 L
  obtain ⟨μ, R, r1, r2, aux_sym_1252, aux_sym_8663⟩ := AuxNs3482.aux_decl_128 _ _ ι Ω _ _ Y (Sum.elim (algebraMap aux_sym_7787 Ω) b) ((Fintype.card_fin _).trans_le
    ((show M + 2 ≤ k + 2 by omega).trans (Nat.le_self_pow (n := M + 3) (by omega) _))) aux_sym_2778
  have v : ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F] (w : Option (Fin κ) → F) (r : MvPolynomial (aux_sym_7787 ⊕ Option (Fin κ)) ℤ),
      aeval w (aeval (Sum.elim C X) r : MvPolynomial (Option (Fin κ)) aux_sym_7787) = aeval (Sum.elim (algebraMap aux_sym_7787 F) w) r := fun F _ _ w r =>
    (aux_sym_5461 (aeval w : MvPolynomial (Option (Fin κ)) aux_sym_7787 →ₐ[aux_sym_7787] F).toRingHom _ r).trans
      (congrArg (aeval · r) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩)))
  have dg := mvpoly_aeval_le_of_alg_hom_lem_4 (R := ℤ) (K := aux_sym_7787) (τ := Option (Fin κ)) (f := Sum.elim C X) (fun r => by
    rw [eq_intCast, ← map_intCast (C : aux_sym_7787 →+* MvPolynomial (Option (Fin κ)) aux_sym_7787), totalDegree_C]) (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩) μ
  refine ⟨aeval (Sum.elim C X) μ, fun z => r2 (by rw [← v, z, map_zero]), dg.trans
      ((r1.1.trans (Nat.sub_le _ _)).trans (aux_decl_769 7 0 (AuxNs3482.C.aux_lem_4710 (((a (by omega)).pow (a (by omega))).add (.aux_lem_283 (by norm_num)))))),
    by_contra fun n => ?_⟩
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := (y2 Ω b).1 ((aux_sym_8663 L _ (fun z => n ((v L _ μ).trans z)) fun r q => by
    rw [← v, ib.eq_zero_of_aeval_eq_zero _ ((v Ω b r).trans (aux_sym_1252 r q).2), map_zero]).1 ((y2 L _).2 ⟨x, fun P h => by
      rw [← sum_homogeneousComponent P, map_sum]
      exact Finset.sum_eq_zero fun d _ => (hx _ _ (homogeneousComponent_isHomogeneous d P)).2 (D.hom P h d), x1,
        funext fun t => by cases t <;> rfl⟩))
  exact (aux_decl_210 D.prime D.hom D.dim).2 (fun t => t.elim (e 0) fun t => t.elim i fun j => e j.succ) z aux_sym_7014 aux_sym_619 (aux_sym_2634 ▸ ib)

theorem rel (al : AuxNs6005.auxDef_9491) {L σ : Type} [Field L] [Algebra aux_sym_7787 L] [Fintype σ] {x : σ → L} {y : Fin κ → L} {g : ℕ} (h : aux_sym_9203 aux_sym_7787 g y x) :
    ∃ P : MvPolynomial (Option (σ ⊕ Fin κ)) aux_sym_7787, P ≠ 0 ∧ P.totalDegree ≤ T 8 (3 * g + 2) ∧
      aeval (fun o : Option (σ ⊕ Fin κ) => o.elim (∑ j, X j * C (x j)) (Sum.elim X (C ∘ y)) : _ → MvPolynomial σ L) P = 0 := by
  obtain ⟨F, _, _, φ, j⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra aux_sym_7787 F) (φ : MvPolynomial σ L →ₐ[aux_sym_7787] F), Function.Injective φ :=
    ⟨FractionRing (MvPolynomial σ L), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, IsFractionRing.injective _ _⟩
  have c := h.2.1
  obtain ⟨P, p1, p2, aux_sym_838⟩ := (al aux_sym_7787 F (σ ⊕ Fin κ) (σ ⊕ σ) (3 * g + 2) (φ ∘ Sum.elim X (C ∘ y)) (φ ∘ Sum.elim X (C ∘ x))
    ⟨(h.1.sumElim_comp (algebraicIndependent_X σ L)).map' j, by rw [Fintype.card_sum, Fintype.card_sum]; omega, by
      rintro (t | t)
      · exact ⟨X none - X (some (inl t)), X_injective.ne (Option.some_ne_none _).symm ∘ sub_eq_zero.1, (totalDegree_sub _ _).trans (by simp), by simp⟩
      · obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h.2.2 t
        refine ⟨rename (Option.map inr) Q, (map_ne_zero_iff _ (rename_injective _ (Option.map_injective inr_injective))).2 aux_sym_1323,
          (totalDegree_rename_le _ _).trans (by omega), ?_⟩
        have := congrArg (φ.comp (IsScalarTower.toAlgHom aux_sym_7787 L _)) aux_sym_4257
        rw [← AlgHom.comp_apply, comp_aeval, map_zero] at this
        rw [aeval_rename, ← this]
        exact congrArg (aeval · Q) (funext fun o => by cases o <;> rfl)⟩).1
    (Polynomial.X - Polynomial.C (∑ t, X (inl t) * X (inr t))) (φ (∑ j, X j * C (x j))) (by rw [Polynomial.natDegree_X_sub_C]; omega)
    (fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
      any_goals simp
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => (totalDegree_mul _ _).trans (by simp)))
    ((Polynomial.monic_X_sub_C _).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; simp)
  refine ⟨P, p1, p2, j ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval, map_zero, ← aux_sym_838]
  exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)

theorem aux_sym_187 (gp : auxDef_144) (al : AuxNs6005.auxDef_9491) (aux_sym_10007 : AuxNs3345.M.aux_sym_8992) (fr : AuxNs3345.M.auxDef_12162) : AuxNs3165 := fun M κ δ D k G o => by
  obtain ⟨L, _, _, x, e, hx, he, x1, aux_sym_3939⟩ := gp M κ δ D k G o
  obtain ⟨P, p1, p2, aux_sym_838⟩ := rel al aux_sym_3939
  replace p2 : P.totalDegree ≤ T 20 k := p2.trans (aux_le_lem_10082 (aux_decl_769 2 9 (((Le.aux_lem_283 (by norm_num)).mul (.aux_decl_256 le_rfl)).add (.aux_lem_283 (by norm_num))) le_rfl))
  refine ⟨_, le_rfl, e, ?_⟩
  generalize T 20 k = d at p2
  obtain ⟨n, χ, A, c, w, ⟨aux_sym_6643, aux_sym_3055⟩, n1, c1, c2, aux_sym_10146, c0, hA⟩ := aux_sym_168 x aux_sym_3939.1 p1 p2 rfl (fun _ => rfl) (fun _ => rfl) aux_sym_838
  have aux_sym_5892 : AlgebraicIndependent aux_sym_7787 fun j : Fin κ => w j.succ := (funext aux_sym_3055).symm ▸ aux_sym_3939.1
  obtain ⟨u, rfl⟩ := (fr aux_sym_7787 κ d).2.2.1 χ c2
  choose a ha using fun i => (fr aux_sym_7787 κ d).2.2.1 (A i) (hA i).1
  obtain ⟨α, a1, a2⟩ := ne_zero_of_aeval_lem_4 (v := w) (Fin.succ_injective κ) aux_sym_5892 (s := 0) (fun t h => Fin.exists_succ_eq.2 h) c1.ne_zero aux_sym_10146
  obtain ⟨μ, m1, aux_sym_1112⟩ := ((fr aux_sym_7787 κ d).2.2.2 u).2.2 α a1
  have v : ∀ R, aeval x (aux_decl_188 e (fun i => (n i : aux_sym_7787)) R) = aeval w (aux_sym_1602 R) := fun R => by
    rw [aux_decl_188, aux_sym_1602, aeval_bind₁, aeval_bind₁]
    exact congrArg (aeval · R) (funext (Fin.cases (by simp [x1]) (Fin.cases (by simp [aux_sym_6643]) fun j => by simp [aux_sym_3055])))
  have s : (∑ i, C (n i : aux_sym_7787) * X i : AuxStruct153 M aux_sym_7787).IsHomogeneous 1 := .sum _ _ _ fun i _ => (isHomogeneous_X _ i).C_mul _
  have h : ∀ {R : AuxStruct153 (κ + 1) aux_sym_7787} {m}, R.IsHomogeneous m → (aux_decl_188 e (fun i => (n i : aux_sym_7787)) R).IsHomogeneous (1 * m) := fun r =>
    r.aeval _ (Fin.cases (isHomogeneous_X _ (e 0)) (Fin.cases s fun j => isHomogeneous_X _ (e j.succ)))
  have f := fun i => h ((fr aux_sym_7787 (κ + 1) d).1 (a i)).1
  refine ⟨n, u, a, μ, n1, ⟨he, c1, fun R m r => ?_, fun i => (hx _ _ (((f i).mul (isHomogeneous_X _ _)).sub ((f _).mul (isHomogeneous_X _ _)))).1 ?_,
    fun z => c0 ?_⟩, m1, (aux_sym_1112 0).symm.trans_ne a2, ?_⟩
  · rw [← hx _ _ (h r), v]
    exact ⟨aux_sym_10007 aux_sym_7787 L κ _ w c1 aux_sym_5892 aux_sym_10146 _, fun ⟨q, b⟩ => by rw [b, map_mul, aux_sym_10146, zero_mul]⟩
  · rw [map_sub, map_mul, map_mul, v, v, ha, ha, (hA _).2, (hA _).2, aeval_X, aeval_X]; ring
  · rwa [← hx _ _ (f _), v, ha, (hA _).2, x1, one_mul] at z
  · rw [← ((fr aux_sym_7787 κ d).2.2.2 u).2.1 μ m1, show Finsupp.equivFunOnFinite.symm _ = α from Finsupp.ext fun i => (aux_sym_1112 i).symm]
    exact mem_support_iff.1 a1
end AuxNs3345.AuxNs4481
