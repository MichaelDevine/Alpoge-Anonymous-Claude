import Proofs.WittSubspace.RothTheoremWittPrime20
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

noncomputable section
namespace ExplicitBounds.RothTheorem
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section idealWittPrimeDef
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (CoreArithmeticNs16 K dep)}

omit [Fact p.Prime] in
theorem prime_le_lem_106 (v : ConvexMeasureNs106 dep) :
    deg_ne_lem p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [deg_ne_lem, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, val_iff_lem_160]

theorem ideal_submodule_eq_zero_lem_8 {t : ℝ} (ht : t ≤ 0) : (1 : CoreArithmeticNs16 K dep) ∈ idealWittPrimeDef p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [supp_iff_lem_72]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [deg_ne_lem] using ht

theorem witt_subspace_le_lem_198 {t : ℝ} (ht : t ≤ 0) (Q : CoreArithmeticNs16 K dep) : Q ∈ idealWittPrimeDef p K dep n f t := by
  simpa using (idealWittPrimeDef p K dep n f t).mul_mem_left Q (ideal_submodule_eq_zero_lem_8 ht)

theorem witt_subspace_le_of_witt_prime_lem_2 {s t : ℝ} (h : s ≤ t) : idealWittPrimeDef p K dep n f t ≤ idealWittPrimeDef p K dep n f s := by
  unfold idealWittPrimeDef
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [supp_iff_lem_72] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

theorem witt_subspace_le_lem_1306 (s t : ℝ) :
    idealWittPrimeDef p K dep n f s * idealWittPrimeDef p K dep n f t ≤ idealWittPrimeDef p K dep n f (s + t) := by
  unfold idealWittPrimeDef
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, witt_subspace_mem_lem_158 hA hB, by simp⟩

theorem coeff_mem_lem_84 {j : ℕ} (hj : j < n) :
    f.coeff j ∈ idealWittPrimeDef p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : ConvexMeasureNs106 (fun _ : Unit => n)) : CoreArithmeticNs16 K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact ideal_eq_lem_354 _ _⟩)
  rw [supp_iff_lem_72]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (prime_le_lem_106 (p := p) (dep := fun _ : Unit => n)
      (⟨((), j), hj⟩ : ConvexMeasureNs106 (fun _ : Unit => n))).ge

variable (p K dep n f) in
def wittSubspaceDef_68 (t : ℝ) : AddSubgroup (CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) where
  carrier := {G | ∀ J : CombinatoricsGraphNs4 dep, G.coeff J ∈ idealWittPrimeDef p K dep n f (t - deg_ne_lem p 1 J)}
  zero_mem' := by
    intro J
    rw [show (0 : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep).coeff J = 0 from map_zero (lcoeff (CoreArithmeticNs16 K dep) J)]
    exact zero_mem _
  add_mem' := by
    intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (CoreArithmeticNs16 K dep) J) G H]
    exact add_mem (hG J) (hH J)
  neg_mem' := by
    intro G hG J
    rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (CoreArithmeticNs16 K dep) J) G]
    exact neg_mem (hG J)

theorem coeff_mem_lem_114 {t : ℝ} {G : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep} :
    G ∈ wittSubspaceDef_68 p K dep n f t ↔ ∀ J : CombinatoricsGraphNs4 dep, G.coeff J ∈ idealWittPrimeDef p K dep n f (t - deg_ne_lem p 1 J) :=
        Iff.rfl

theorem witt_subspace_mem_lem_358 {t : ℝ} (ht : t ≤ 0)
    (G : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) : G ∈ wittSubspaceDef_68 p K dep n f t :=
  coeff_mem_lem_114.2 fun J => witt_subspace_le_lem_198
    (by linarith [witt_subspace_le_lem_98 (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

theorem witt_subspace_le_lem_862 {s t : ℝ} (h : s ≤ t) : wittSubspaceDef_68 p K dep n f t ≤ wittSubspaceDef_68 p K dep n f s :=
  fun _ hG => coeff_mem_lem_114.2 fun J => witt_subspace_le_of_witt_prime_lem_2 (by linarith) (coeff_mem_lem_114.1 hG J)

theorem witt_subspace_mem_lem_452 {s t : ℝ} {G H : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep} (hG : G ∈ wittSubspaceDef_68 p K dep n f s)
    (hH : H ∈ wittSubspaceDef_68 p K dep n f t) : G * H ∈ wittSubspaceDef_68 p K dep n f (s + t) := by
  classical
  rw [coeff_mem_lem_114]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have matrix_eq_zero_lem_168 : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - deg_ne_lem p 1 J = (s - deg_ne_lem p 1 x.1) + (t - deg_ne_lem p 1 x.2) := by
    rw [← matrix_eq_zero_lem_168, witt_subspace_le_lem_1044]
    ring
  rw [hd]
  exact witt_subspace_le_lem_1306 _ _ (Ideal.mul_mem_mul (coeff_mem_lem_114.1 hG x.1) (coeff_mem_lem_114.1 hH x.2))

theorem witt_subspace_mem_lem_550 {t : ℝ} {G : CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep} (hG : G ∈ wittSubspaceDef_68 p K dep n f t) (k : ℕ) :
    G ^ k ∈ wittSubspaceDef_68 p K dep n f (k * t) := by
  induction k with
  | zero => exact witt_subspace_mem_lem_358 (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := witt_subspace_mem_lem_452 ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

theorem sum_prod_mem_lem_76 {σ : Type} (s : Finset σ) (g : σ → CoreArithmeticNs16 (CoreArithmeticNs16 K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ wittSubspaceDef_68 p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ wittSubspaceDef_68 p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact witt_subspace_mem_lem_358 (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_452 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end idealWittPrimeDef

section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)}

variable (p n α β) in
def mvpolyPolyDef_1098 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n)) where
  F x := wittSubspaceDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := witt_subspace_mem_lem_358 (by simp) _
  mul := by
    intro x y a b ha hb
    have h := witt_subspace_mem_lem_452 ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p /
        (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ wittSubspaceDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β)
        (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

theorem witt_subspace_eq_lem_862 (j : ℕ) : (mvpolyPolyDef_1098 p n α β).F (-1 * (p : ℤ) ^ j) =
    wittSubspaceDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change wittSubspaceDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β)
      (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

theorem witt_subspace_prop_of_witt_lem_38 (m : ℕ) (a : WittVector p (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 p n α β) 0 m a :=
  fun _ _ => witt_subspace_mem_lem_358 (by simp) _

theorem witt_subspace_prop_lem_568 (m : ℕ) (l : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 p n α β) (-1) m (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) l) := by
  intro j _
  rw [witt_subspace_eq_lem_862]
  by_cases hj : j < n
  · have hc : (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : ConvexMeasureNs106 (wittPrimeDef_20 n)) : CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n)) := by
      simp [threeSiteGhzOrWittVar, wittPrimeDef_20, hj]
    rw [hc, coeff_mem_lem_114]
    intro J
    erw [coeff_X']
    split_ifs with matrix_eq_zero_lem_168
    · subst matrix_eq_zero_lem_168
      exact ideal_submodule_eq_zero_lem_8 (sub_nonpos.2
        (prime_le_lem_106 (p := p) (dep := wittPrimeDef_20 n) (⟨(l, j), hj⟩ : ConvexMeasureNs106 (wittPrimeDef_20 n))).ge)
    · exact zero_mem _
  · have hc : (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) l).coeff j = 0 := by
      simp [threeSiteGhzOrWittVar, wittPrimeDef_20, hj]
    rw [hc]
    exact zero_mem _

theorem witt_prop_lem_2 {m : ℕ} (hm : m < n) :
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 p n α β) (-1) m
      (WittVector.map (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))
        (wittWittPrimeDef p n α β)) := by
  intro j hj
  rw [witt_subspace_eq_lem_862, WittVector.map_coeff, coeff_mem_lem_114]
  intro J
  rw [coeff_C]
  split_ifs with matrix_eq_zero_lem_168
  · subst matrix_eq_zero_lem_168
    rw [show deg_ne_lem p 1 (0 : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) = 0 by simp [deg_ne_lem], sub_zero]
    exact coeff_mem_lem_84 (hj.trans_lt hm)
  · exact zero_mem _

theorem coeff_mem_lem_194 {j : ℕ} (hj : j < n) :
    core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) ((wittWittPrimeDef p n α β).coeff j) ∈
      wittSubspaceDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      WittVector.map (core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) :
        CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))
        (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))) γ) =
      WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p),
      WittVector.map (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))
        (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))) γ) =
      WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) :
        CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))
        (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) l)) =
      WittVector.truncate n
        (WittVector.map
            (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))
          (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) l) + threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) l) :=
    fun l => witt_eq_lem_228 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := wittPrimeDef_20 n)
      (ArtinGaloisNs1088.map (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))
        (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) + threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))) l
  have key : WittVector.truncate n
      (WittVector.map (core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) :
        CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n)) (wittWittPrimeDef p n α β)) =
      WittVector.truncate n
        (WittVector.map
            (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))
          (wittWittPrimeDef p n α β) +
        (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))) α *
            threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) 0 +
          WittVector.map
              (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))) β *
            threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) 1)) := by
    simp only [wittWittPrimeDef, map_add, map_mul, hα, hα', ht]
    ring
  have hc : core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) ((wittWittPrimeDef p n α β).coeff j) =
      (WittVector.map (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))
          (wittWittPrimeDef p n α β) +
        (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))) α *
            threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) 0 +
          WittVector.map
              (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))) β *
            threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 p n α β) (-1) j
      (WittVector.map (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))
          (wittWittPrimeDef p n α β) +
        (WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))) α *
            threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) 0 +
          WittVector.map
              (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n))) β *
            threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) 1)) :=
    (witt_prop_lem_2 hj).add ((((witt_subspace_prop_of_witt_lem_38 j _).mul (witt_subspace_prop_lem_568 j 0)).add
      ((witt_subspace_prop_of_witt_lem_38 j _).mul (witt_subspace_prop_lem_568 j 1))).core_arithmetic_eq_lem_216 (by norm_num))
  have h := hI j le_rfl
  rw [witt_subspace_eq_lem_862] at h
  rw [hc]
  exact h

theorem witt_subspace_mem_lem_574 {ν : ℝ} {A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n)}
    (hA : A ∈ IsSubmoduleAbsLePred4 p (fun _ : Unit => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ν) :
    core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)
            (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => wittWittPrimeDef p n α β) A) ∈
      wittSubspaceDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) ν := by
  rw [supp_iff_lem_72] at hA
  have h_step_hyp_18768 : ∀ a ∈ A.support, core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => wittWittPrimeDef p n α β) (monomial a (A.coeff a))) ∈
        wittSubspaceDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) ν := by
    intro a ha
    have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_lem_76 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := wittPrimeDef_20 n) (n := n)
      (f := wittWittPrimeDef p n α β) a.support
      (fun v => core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) ((wittWittPrimeDef p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => witt_subspace_mem_lem_550 (coeff_mem_lem_194 v.2) _)
    have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, val_iff_lem_160]
    have heq : core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => wittWittPrimeDef p n α β) (monomial a (A.coeff a))) =
        algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (wittPrimeDef_20 n)) (A.coeff a) *
          ∏ v ∈ a.support, core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) ((wittWittPrimeDef p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine witt_subspace_le_lem_862 ?_ (witt_subspace_mem_lem_452 (witt_subspace_mem_lem_358 (t := 0) le_rfl _) mvpoly_poly_tot_deg_le_lem_206)
    rw [zero_add, ← IsPolyCoeffNatDegLePred6]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ h_step_hyp_18768
end linear

theorem witt_subspace_mem_lem_186 : IsWittPrimeLePred2 := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) Q ∈
      wittSubspaceDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) ν := by
    unfold idealWittPrimeDef at hQ
    refine Submodule.span_induction
      (p := fun x _ => core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) x ∈
        wittSubspaceDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact witt_subspace_mem_lem_574 hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := witt_subspace_mem_lem_452
          (witt_subspace_mem_lem_358 (t := 0) le_rfl (core_arithmetic_eq_of_prime_lem_4 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) r)) hx
      rwa [zero_add] at h
  rw [coeff_eq_lem_280]
  exact witt_subspace_le_of_witt_prime_lem_2 (by linarith) (coeff_mem_lem_114.1 hcop I)

end ExplicitBounds.RothTheorem

end
