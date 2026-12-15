module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4EvaluationWittSubspaceEq
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceLt
public import Proofs.WittSubspace.WittSubspaceNs38Bounded2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38.ConvexMeasureNs528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

section Evaluation
variable {γ ι : Type}

theorem witt_subspace_eq_of_mvpoly_poly_lem_22 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (mvpolyPolyDef_454 c x P) = mvpolyPolyDef_454 c (k ∘ x) P := by
  simp only [mvpolyPolyDef_454, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

theorem witt_subspace_eq_of_mvpoly_poly_lem_356 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (zmodDef_250 c x Θ a) = zmodDef_250 c (k ∘ x) (k Θ) a := by
  simp only [zmodDef_250]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => witt_subspace_eq_of_mvpoly_poly_lem_22 k c x P

end Evaluation

theorem mvpoly_poly_le_of_tot_deg_lem {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic) {b : ℕ}
    (hb : ∀ k, (W.coeff k).totalDegree ≤ b) (n : ℕ) : ∀ (F : Polynomial (MvPolynomial σ ℤ)) (d : ℕ),
      (∀ k, n ≤ k → F.coeff k = 0) → (∀ k, (F.coeff k).totalDegree ≤ d) →
      ∀ k, ((F %ₘ W).coeff k).totalDegree ≤ d + n * b := by
  induction n with
  | zero =>
    intro F d hF _ k
    have zero : F = 0 := Polynomial.ext fun j => hF j (Nat.zero_le j)
    simp [zero]
  | succ n ih =>
    intro F d hF hd k
    by_cases hn : n < W.natDegree
    · rw [(Polynomial.modByMonic_eq_self_iff hW).2]
      · exact (hd k).trans (Nat.le_add_right _ _)
      · rw [Polynomial.degree_eq_natDegree hW.ne_zero]
        exact (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun j hj => hF j (by omega)
    have coeff : ∀ j, (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))).coeff j = F.coeff j -
        if n - W.natDegree ≤ j then W.coeff (j - (n - W.natDegree)) * F.coeff n else 0 := fun j => by
      rw [Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
    have statement_type_bridge : F %ₘ W = (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))) %ₘ W := by
      rw [Polynomial.sub_modByMonic, Polynomial.self_mul_modByMonic hW, sub_zero]
    rw [statement_type_bridge]
    refine (ih _ (d + b) (fun j hj => ?_) (fun j => ?_) k).trans (le_of_eq (by ring))
    · rw [coeff, if_pos (by omega)]
      rcases hj.eq_or_lt with rfl | hj
      · rw [show n - (n - W.natDegree) = W.natDegree by omega, hW.coeff_natDegree, one_mul, sub_self]
      · rw [hF j hj, Polynomial.coeff_eq_zero_of_natDegree_lt (p := W) (by omega), zero_mul, sub_zero]
    · rw [coeff]
      refine (totalDegree_sub _ _).trans (max_le ((hd j).trans (Nat.le_add_right _ _)) ?_)
      split_ifs
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hb _) (hd n)).trans (add_comm b d).le)
      · simp

def artinGaloisDef_1252 (b : ℕ) : ℕ := 1 + b + b + (b + (2 * b + 1) * b)

variable {γ Φ B : Type} [Fintype Φ] [Fintype B] {s : ℕ}

theorem witt_subspace_le_lem_842 {𝓜 : ArtinGaloisNs80 γ s Φ B} {b : ℕ} (h : PolynomialRingsNs1628 b 𝓜) :
    polyCoeffNatDegDef 𝓜 ≤ artinGaloisDef_1252 b := by
  obtain ⟨hdl, hW, h_le_hyp_4608, -, hP⟩ := h
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Finset.sup_le fun β _ => (hP β).1) 1) hdl.1)
    (Finset.sup_le fun t _ => mvpoly_poly_le_of_tot_deg_lem 𝓜.monic.1 (fun k => (hW.2 k).1) _ _ _
      (fun k hk => ?_) (fun k => ?_) _)
  · have ha := t.2.1.2
    have hd := (h_le_hyp_4608 t.1).1
    have hρ := hW.1
    rw [Polynomial.coeff_mul_X_pow', if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((h_le_hyp_4608 t.1).2 _).1
    · simp

theorem witt_prop_of_prime_lem_2 (𝓜 : ArtinGaloisNs80 γ s Φ B) {g : ℕ} (hg : polyCoeffNatDegDef 𝓜 ≤ g) (c : γ → ℤ) (hc : 𝓜.MatrixLinearNs622 c) :
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : WittSubspaceNs1086 ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
      (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.val_exists_lem β = M.gen (𝓜.absDef_232 β)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
        (Θ : TruncatedWittVector p n S), IsUnit (mvpolyPolyDef_454 c T 𝓜.dl) → zmodDef_250 c T Θ 𝓜.W = 0 →
        ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
          ∀ f, mvpolyPolyDef_454 c T 𝓜.dl * χ (M.gen f) = zmodDef_250 c T Θ (𝓜.el f) := by
  classical
  obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_38746, core_arithmetic_exists_lem_630⟩ := hc (MvpolyPolyStruct44 𝓜 c) (mvpolyPolyDef_1206 𝓜 c) (AdjoinRoot.root _) (mvpolyPolyDef_820 𝓜 c)
    (witt_subspace_eq_lem_2514 𝓜 c) (mvpoly_poly_eq_zero_lem_134 𝓜 c) (witt_subspace_eq_lem_2356 𝓜 c)
  have hT : (fun i => mvpolyPolyDef_820 𝓜 c (𝓜.fr 𝓜.root i)) = mvpolyPolyDef_1206 𝓜 c := funext witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_step_hyp_8506 : ∀ β, 𝓜.arg (mvpolyPolyDef_820 𝓜 c) β =
      fun o : Option (Fin s) => mvpolyPolyDef_820 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have supp_coeff_le_of_mvpoly_poly_lem_80 : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < polyCoeffNatDegDef 𝓜 := by
    unfold polyCoeffNatDegDef; omega
  letI : Algebra ℤ (MvpolyPolyStruct44 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨MvpolyPolyStruct44 𝓜 c, inferInstance,
    { gen := mvpolyPolyDef_820 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      finrank_le_lem_280 := 𝓜.finrank_le_lem_280
      nat_deg_prop_of_poly_coeff_lem_2 := 𝓜.nat_deg_prop_of_poly_coeff_lem_2
      step := 𝓜.step
      P := fun β => mvpolyPolyDef_454 c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (mvpoly_poly_tot_deg_le_lem_108 c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := core_arithmetic_exists_lem_630 β hβ
        rw [h_step_hyp_8506] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [mvpoly_poly_eq_lem_560]; exact h1
        · rw [mvpoly_poly_deriv_eq_lem_32, mvpoly_poly_eq_lem_560]; exact h2
        · rw [mvpoly_poly_deriv_eq_lem_32, mvpoly_poly_eq_lem_560]; exact h3
      jac := fun β => mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 β) * ∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i))
      prod_eq_lem_36 := by
        show mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 𝓜.root) * ∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [h_step_hyp_38746, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← witt_subspace_prop_of_mvpoly_poly_lem_138 i]; exact (hinv _).1
      prod_eq_lem_146 := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := core_arithmetic_exists_lem_630 β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 β) * (∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i))) * mvpolyPolyDef_820 𝓜 c (𝓜.u' β) =
          -(mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 (𝓜.par β)) * (∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * mvpolyPolyDef_820 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact witt_subspace_eq_lem_2718 _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := mvpolyPolyDef_1326 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      prop_fld_1652 := by simp
      tot_deg_le_fld_4 := ⟨by rw [hT, mvpoly_poly_eq_lem_560]; exact witt_subspace_eq_lem_2514 𝓜 c,
        (mvpoly_poly_tot_deg_le_lem_108 c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => mvpolyPolyDef_454 c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (mvpoly_poly_tot_deg_le_lem_108 c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [mvpolyPolyDef_1326, mvpoly_poly_eq_lem_560]; exact poly_coeff_prop_of_sum_lem 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl h_prod_ne_zero_hyp_6 => ?_⟩
  · show (mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 β) * ∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, mvpolyPolyDef_820 𝓜 c (𝓜.fr β i) =
      mvpolyPolyDef_820 𝓜 c (𝓜.absDef_232 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (mvpolyPolyDef_454 c X P) = mvpolyPolyDef_454 c T P := fun P =>
      (witt_subspace_eq_of_mvpoly_poly_lem_22 (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => mvpolyPolyDef_454 c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (mvpolyPolyDef_1326 𝓜 c)) := by
      rw [mvpolyPolyDef_1326, hφ]; exact hdl
    obtain ⟨h_mvpoly_poly_hyp_26, hφ1⟩ : ∃ h_mvpoly_poly_hyp_26 : Localization.Away (mvpolyPolyDef_1326 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, h_mvpoly_poly_hyp_26 (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (mvpolyPolyDef_1326 𝓜 c)) (mvpolyPolyDef_1326 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (mvpolyPolyDef_1326 𝓜 c) hu P⟩
    have h_step_hyp_61292 : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyPolyDef_1326 𝓜 c))).comp
        (mvpolyPolyDef_454 c X))).eval₂ h_mvpoly_poly_hyp_26 Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show h_mvpoly_poly_hyp_26.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (mvpolyPolyDef_1326 𝓜 c))).comp (mvpolyPolyDef_454 c X)) =
          mvpolyPolyDef_454 c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact h_prod_ne_zero_hyp_6
    obtain ⟨χ, hχ, h_step_hyp_45468⟩ : ∃ χ : MvpolyPolyStruct44 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = h_mvpoly_poly_hyp_26 a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift h_mvpoly_poly_hyp_26 Θ h_step_hyp_61292, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have h_mem_hyp_2666 : χ ∘ mvpolyPolyDef_1206 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, mvpolyPolyDef_1206, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (mvpolyPolyDef_820 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138 i]; exact congrFun h_mem_hyp_2666 i
    · show mvpolyPolyDef_454 c T 𝓜.dl * χ (mvpolyPolyDef_820 𝓜 c f) = zmodDef_250 c T Θ (𝓜.el f)
      rw [← h_mem_hyp_2666, ← h_step_hyp_45468, ← witt_subspace_eq_of_mvpoly_poly_lem_22, ← witt_subspace_eq_of_mvpoly_poly_lem_356, ← map_mul, witt_subspace_eq_lem_2356]

theorem witt_subspace_exists_of_prime_card_lem (h_step_hyp_57816 : ∀ (p : ℕ) [Fact p.Prime], IsWittCardExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p)) (𝓜 : ArtinGaloisNs80 γ s Φ B) (hs : 0 < s)
    {g c' : ℕ} (hg : polyCoeffNatDegDef 𝓜 ≤ g) (hc' : 1 ≤ c')
    (h_card_hyp_132 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c') {l A : ℕ}
    (𝒜 : wittSubspaceDef_950 γ Φ B s A)
    (hA : IsWittSubspaceEqPred1530 𝓜 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') (27 * g * s ^ 2 * (4 * c')) 𝒜) (κ : γ → ℤ)
    (hκ : 𝓜.MatrixLinearNs622 κ) (p : ℕ) [Fact p.Prime] (hp : 2 * 2 ^ l ≤ p) (h_eq_hyp_6110 : A < p) :
    ∃ (Q₀ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => 2 ^ l + 1)
      (R : WittSubspaceNs338 B s A → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
      Q₀ ≠ 0 ∧ Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      ∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        R f ∈ IsSubmoduleAbsLePred p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        𝒜.PolynomialRingsNs232 κ p (2 ^ l + 1) f Q₀ (R f) := by
  obtain ⟨𝒜', _, M, hfr, witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_25648, hχ⟩ := witt_prop_of_prime_lem_2 𝓜 hg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_24324, h_mem_hyp_2912⟩ := h_step_hyp_57816 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    h_card_hyp_132
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : WittSubspaceNs338 B s A, ∃ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ IsSubmoduleAbsLePred p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ IsSubmoduleAbsLePred p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.PolynomialRingsNs232 κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.IsWittPropPred p (MatrixLinearNs370.AlgClosureLoc6 p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.mvpolyPolyIdealDef_196
        f.expDef_4 (f.sumDef_144 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have h_step_hyp_43844 : f.expDef_4 = 0 := by simp [WittSubspaceNs338.expDef_4, hk]
        by_cases he : f.mvpolyPolyIdealDef_196 = 0
        · have hN : f.sumDef_144 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [WittSubspaceNs338.sumDef_144, hk,      he]
          rw [h_step_hyp_43844, hN, zero_mul, he]
          exact (h_mem_hyp_2912 f.1).1
        · have hN : f.sumDef_144 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.mvpolyPolyIdealDef_196 i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [WittSubspaceNs338.sumDef_144, hk,      he]
          rw [h_step_hyp_43844, hN]
          refine (h_mem_hyp_2912 f.1).2.1 f.mvpolyPolyIdealDef_196 ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast h_eq_hyp_6110
          rw [abs_lt]
          simp only [WittSubspaceNs338.mvpolyPolyIdealDef_196]
          constructor <;> linarith [hb.1,   hb.2]
      · have h_step_hyp_43844 : f.expDef_4 = 1 := by simp [WittSubspaceNs338.expDef_4, hk]
        have hN : f.sumDef_144 l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [WittSubspaceNs338.sumDef_144, hk]
        rw [h_step_hyp_43844, hN]
        exact (h_mem_hyp_2912 f.1).2.2 f.mvpolyPolyIdealDef_196
    obtain ⟨R, h1, h2, h3⟩ := witt_subspace_prop_of_witt_prime_lem 𝓜 𝒜 hA κ hκ p M hfr witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_25648 (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff matrix_linear_eq_lem_7668.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff matrix_linear_eq_lem_7668.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, h_ne_zero_hyp_604, ?_, hR⟩
  refine supp_iff_lem_50.2 fun e he => (supp_iff_lem_50.1 h_step_hyp_24324 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38.ConvexMeasureNs528
