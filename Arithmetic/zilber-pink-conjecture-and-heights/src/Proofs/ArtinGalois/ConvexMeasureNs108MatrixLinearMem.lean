import Proofs.ArtinGalois.ConvexMeasureNs108MatrixLinear120

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs108
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K] [IsGalois L K] {R : Set (CoreArithmeticNs226 L)} {l : ℕ}

theorem matrix_linear_mem_lem_2396 {M : Type} [AddGroup M] {H : AddSubgroup M} {a b : M} (e : a = b) (m : b ∈ H) : a ∈ H := e ▸ m
variable (L) in
def MatrixLinearNs718 (w : CoreArithmeticNs226 K) : Prop := ∀ g : Gal(K/L), matrixLinearDef_666 g w = w → g = 1
theorem card_le_of_mvpoly_poly_lem_20 {w v : CoreArithmeticNs226 K} (h : MatrixLinearNs718 L v) (e : deriv_norm_integral_le_lem_2 L w = deriv_norm_integral_le_lem_2 L v) : (∑ g : Gal(K/L), if matrixLinearDef_666 g w = v then (1 : ℤ) else 0) = 1 := by
  obtain ⟨g, rfl⟩ := matrix_linear_exists_lem_1406 e.symm
  refine (Finset.sum_eq_single g⁻¹ (fun a _ n => if_neg fun z => n (eq_inv_of_mul_eq_one_right (h (g * a) z))) (by simp)).trans (if_pos ?_)
  exact congrArg (matrixLinearDef_666 · v) (mul_inv_cancel g)
theorem MatrixLinearNs718.galois_mem_lem {w : CoreArithmeticNs226 K} (h : MatrixLinearNs718 L w) : SchemesCurvesNs752 (algebraMap L K) w := (convex_measure_eq_lem_120 (L := L) w).elim fun _ e => ConvexMeasureNs108.galois_mem_lem ((e w rfl).trans (card_le_of_mvpoly_poly_lem_20 h rfl))
omit [NumberField L] [NumberField K] [IsGalois L K] in
theorem all [FiniteDimensional L K] {σ : Gal(K/L)} (s : ∀ g, g ∈ Subgroup.zpowers σ) {P : Gal(K/L) → Prop} (a : P 1)
    (b : ∀ g, P g → P (σ * g)) (g : Gal(K/L)) : P g := by
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (s g)
  induction n with
  | zero => exact a
  | succ n ih => exact (congrArg P (pow_succ' σ n)).mpr (b _ ih)

def submoduleMatrixDef (R S : Set (CoreArithmeticNs226 L)) (Y T : AddSubgroup (MatrixLinearNs556 L)) : AddSubgroup (CoreArithmeticNs1746 L) where
  carrier := {d | ∃ z ∈ Y, ∃ x ∈ T, ∀ v ∉ R, d v = nat_deg_exists_lem v z + if v ∈ S then 0 else nat_deg_exists_lem v x}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨z, a, x, b, e⟩ ⟨z', a', x', b', e'⟩ => ⟨z + z', add_mem a a', x + x', add_mem b b', fun v m => by
    rw [Finsupp.add_apply, e v m, e' v m, map_add, map_add]; split_ifs <;> ring⟩
  neg_mem' := fun ⟨z, a, x, b, e⟩ => ⟨-z, neg_mem a, -x, neg_mem b, fun v m => by
    rw [Finsupp.neg_apply, e v m, map_neg, map_neg]; split_ifs <;> ring⟩

theorem artin_galois_mem_lem_526 [IsTotallyComplex L] (p : l.Prime) (d : finrank L K = l) (f : R.Finite) (r : ∀ w : CoreArithmeticNs226 K, deriv_norm_integral_le_lem_2 L w ∉ R → SchemesCurvesNs752 (algebraMap L K) w) :
    ∃ (k : ℕ) (H : AddSubgroup (CoreArithmeticNs1746 L)), (∀ z ∈ V R k, val_iff_lem_160 z ∈ H) ∧ (∀ v, l • .single v 1 ∈ H) ∧ (∀ v ∈ R, .single v 1 ∈ H) ∧
      (∀ w : CoreArithmeticNs226 K, MatrixLinearNs718 L w → .single (deriv_norm_integral_le_lem_2 L w) 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have := Fact.mk p
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have ideal_norm_ideal_iff_lem := isCyclic_of_prime_card c
  obtain ⟨σ, s⟩ := ideal_norm_ideal_iff_lem.exists_generator
  obtain ⟨W, k, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := core_arithmetic_eq_lem_236 K f
  obtain ⟨A, a1, a2⟩ := matrixLinearDef_1376 L
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrixLinearDef_1376 K
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ : ∃ S : Set (CoreArithmeticNs226 L), S.Finite ∧ R ⊆ S ∧ A ⊆ S ∧ B ⊆ deriv_norm_integral_le_lem_2 L ⁻¹' S := ⟨R ∪ A ∪ deriv_norm_integral_le_lem_2 L '' B,
    (f.union a1).union (mvpoly_poly_eq_lem_1986.image _), fun _ m => .inl (.inl m), fun _ m => .inl (.inr m), fun w m => .inr ⟨w, m, rfl⟩⟩
  have submoduleMatrixSubmoduleDef := core_arithmetic_eq_lem_22116 (algebraMap L K) s1
  let T : AddSubgroup (MatrixLinearNs556 L) := U Sᶜ ⊔ (val_iff_lem_8 (K := K) L).range ⊔ (W ⊓ U (deriv_norm_integral_le_lem_2 L ⁻¹' S)).comap (up K)
  let H := submoduleMatrixDef R S ((V (deriv_norm_integral_le_lem_2 L ⁻¹' R) k).comap (up K)) T
  have n : ∀ (v : CoreArithmeticNs226 K) (n : ℤ), (∀ w, deriv_norm_integral_le_lem_2 L w = deriv_norm_integral_le_lem_2 L v → (∑ g : Gal(K/L), if matrixLinearDef_666 g w = v then 1 else 0) = n) →
      Finsupp.single (deriv_norm_integral_le_lem_2 L v) n ∈ H := fun v n h => by
    obtain ⟨y, e⟩ := val_exists_lem_54 submoduleMatrixSubmoduleDef (fun w => if deriv_norm_integral_le_lem_2 L w ∈ R then 0 else Finsupp.single v 1 w) k
    obtain ⟨π, q⟩ := polynomial_rings_eq_lem_4406 (.single v 1)
    refine ⟨val_iff_lem_8 L y, by rw [AddSubgroup.mem_comap, sum_eq_lem_1508]; exact sum_mem fun g _ => artin_galois_mem_lem_150 g fun w m => (e w (s2 m)).2 (if_pos m) w rfl, val_iff_lem_8 L (π - y),
      AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ⟨_, rfl⟩), fun t m => ?_⟩
    obtain ⟨w, rfl⟩ := artin_galois_exists_lem_802 (algebraMap L K) t
    have : Finsupp.single (deriv_norm_integral_le_lem_2 L v) n (deriv_norm_integral_le_lem_2 L w) = ∑ g : Gal(K/L), Finsupp.single v (1 : ℤ) (matrixLinearDef_666 g w) := by
      by_cases z : deriv_norm_integral_le_lem_2 L w = deriv_norm_integral_le_lem_2 L v
      · rw [z, Finsupp.single_eq_same, ← h w z]
        exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl
      · rw [Finsupp.single_eq_of_ne z]
        exact (Finset.sum_eq_zero fun g _ => Finsupp.single_eq_of_ne fun q : matrixLinearDef_666 g w = v => z (q ▸ (artin_galois_eq_lem_6556 w g).symm)).symm
    rw [this, ← (r w m).2, ← (r w m).2]
    split_ifs with z
    · rw [add_zero, sum_exists_lem_134]
      exact Finset.sum_congr rfl fun g _ => ((e _ (show deriv_norm_integral_le_lem_2 L (matrixLinearDef_666 g w) ∈ S from (artin_galois_eq_lem_6556 w g).symm ▸ z)).1.trans
        (if_neg (by rwa [artin_galois_eq_lem_6556]))).symm
    · rw [← map_add, ← map_add, ← map_add, add_sub_cancel, sum_exists_lem_134]
      exact Finset.sum_congr rfl fun g _ => (q _ fun t => z (Set.mem_of_eq_of_mem (artin_galois_eq_lem_6556 w g).symm (witt_subspace_eq_lem_3180 t))).symm
  have n1 := fun w (h : MatrixLinearNs718 L w) => n w 1 fun _ => card_le_of_mvpoly_poly_lem_20 h
  refine ⟨k, H, fun z m => ⟨z, artin_galois_mem_lem_1144 _ m, 0, zero_mem _, fun v _ => by simp [witt_subspace_ne_zero_lem_166]⟩, fun v => ?_, fun v m =>
    ⟨0, zero_mem _, 0, zero_mem _, fun t q => by simp [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem m q).symm]⟩, n1,
    not_forall.1 fun top => ?_⟩
  · obtain ⟨w, rfl⟩ := artin_galois_exists_lem_802 (algebraMap L K) v
    by_cases h : MatrixLinearNs718 L w
    · exact nsmul_mem (n1 w h) l
    obtain ⟨g, e⟩ := not_forall.1 h
    have x := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 e).2) (P := fun a => matrixLinearDef_666 a w = w) (matrix_linear_mem_lem_1402 w)
      fun a q => by rw [matrix_linear_mem_lem_1366, (Classical.not_imp.1 e).1, q]
    rw [Finsupp.smul_single, nsmul_one]
    refine n w l fun t q => ?_
    obtain ⟨a, rfl⟩ := matrix_linear_exists_lem_1406 q.symm
    simp only [x, if_true, Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card, c]
  have submoduleDef_184 : ∀ x, x ∈ T := fun x => by
    obtain ⟨z, a, y, b, e⟩ := gen (H := H) (d := (val_iff_lem_160 x).filter (· ∉ S)) fun v _ => top v
    rw [show x = x - z - y + z + y by abel]
    refine add_mem (add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left fun v m => ?_))
      (AddSubgroup.mem_sup_right ⟨abelianHeightsDef_260 a, fun w m => (em (deriv_norm_integral_le_lem_2 L w ∈ R)).elim (witt_subspace_le_lem_920 a w) fun q => (artin_galois_iff_lem_330 _ w z).2 ?_⟩)) b
    · have := e v fun q => m (s2 q)
      rw [Finsupp.filter_apply_pos (· ∉ S) _ m, if_neg (show v ∉ S from m), witt_subspace_ne_zero_lem_166] at this
      rw [map_sub, map_sub, this]; ring
    · have := e _ q
      rwa [Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 m), if_pos (show deriv_norm_integral_le_lem_2 L w ∈ S from m), add_zero, eq_comm] at this
  let ρ := rho L K
  have fx : ∀ c : MatrixLinearNs556 L, (ρ σ - 1) (up K c) = 0 := fun c => sub_eq_zero.2 (witt_subspace_eq_lem_3356 (σ.commutes _))
  have cyc : ∀ Y : AddSubgroup (MatrixLinearNs556 K), (∀ g : Gal(K/L), ∀ x ∈ Y, absDef_14 g x ∈ Y) → ∀ x, absDef_14 σ x - x ∈ Y → ∀ g : Gal(K/L), absDef_14 g x - x ∈ Y :=
    fun Y a x b => all s (matrix_linear_mem_lem_2396 (sub_self x) (zero_mem Y)) fun g q => matrix_linear_mem_lem_2396
      (by rw [map_sub, sub_add_sub_cancel]; rfl) (add_mem (a σ _ q) b)
  have core_arithmetic_eq_lem_10620 : ∀ (Y : Set (CoreArithmeticNs226 L)) x, absDef_14 σ x - x ∈ U (deriv_norm_integral_le_lem_2 L ⁻¹' Y) → ∃ e : CoreArithmeticNs1746 L, ∀ w, deriv_norm_integral_le_lem_2 L w ∈ Y → deriv_norm_integral_le_lem_2 L w ∉ R → nat_deg_exists_lem w x = e (deriv_norm_integral_le_lem_2 L w) :=
    fun Y x a => ⟨(val_iff_lem_160 (val_iff_lem_8 L x)).mapRange (· / l) (Int.zero_ediv _), fun w m q => by
      rw [Finsupp.mapRange_apply, witt_subspace_ne_zero_lem_166, ← (r w q).2, sum_eq_lem_1508, map_sum, Finset.sum_congr rfl fun g _ => sub_eq_zero.1
        ((map_sub _ _ _).symm.trans (cyc _ (fun g _ => galois_sum_mem_lem g) x a g w m)), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, c, nsmul_eq_mul, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 p.ne_zero)]⟩
  have nN : ∀ y, (∑ g, ρ g) y = up K (val_iff_lem_8 L y) := fun y => (AddMonoidHom.finsetSum_apply _ _ _).trans (sum_eq_lem_1508 y).symm
  have o := (orderOf_eq_card_of_forall_mem_zpowers s).trans c
  obtain ⟨e1, -, e2⟩ := finrank_card_ne_zero_lem submoduleMatrixSubmoduleDef
  have le : V (deriv_norm_integral_le_lem_2 L ⁻¹' S) k ≤ W ⊓ U (deriv_norm_integral_le_lem_2 L ⁻¹' S) := le_inf ((LinearRecurrenceNs162 (Set.preimage_mono s2) le_rfl).trans abelianHeightsDef_260) witt_subspace_le_lem_920
  have H1 : U (deriv_norm_integral_le_lem_2 L ⁻¹' S)ᶜ ⊓ (∑ g, ρ g).ker ≤ (U (deriv_norm_integral_le_lem_2 L ⁻¹' S)ᶜ).map (ρ σ - 1 : AddMonoid.End (MatrixLinearNs556 K)) := fun x m => by
      have log_sum_prod_exists_lem : (∑ g, ρ g) (-x) = 0 := by rw [map_neg, show (∑ g, ρ g) x = 0 from (AddSubgroup.mem_inf.1 m).2, neg_zero]
      rw [nN] at log_sum_prod_exists_lem
      obtain ⟨y, q⟩ := groupCohomology.exists_div_of_norm_eq_one s (x := u (-x)) ((algebraMap L K).injective
        ((congrArg u log_sum_prod_exists_lem).trans (map_one (algebraMap L K)).symm))
      obtain ⟨y, q⟩ : ∃ y : MatrixLinearNs556 K, absDef_14 σ y - y = x := ⟨.ofMul y, by
        rw [← neg_inj, neg_sub]; exact witt_subspace_eq_lem_3356 ((witt_subspace_eq_lem_2216 (.ofMul y) (absDef_14 σ (.ofMul y))).trans q)⟩
      obtain ⟨e, t⟩ := core_arithmetic_eq_lem_10620 Sᶜ y (matrix_linear_mem_lem_2396 q (AddSubgroup.mem_inf.1 m).1)
      obtain ⟨z, j⟩ := a2 e
      exact ⟨y - up K z, fun w v => by
        rw [map_sub, (r w fun i => v (s2 i)).2, j _ fun i => v (witt_subspace_eq_lem_2272 i), t w v fun i => v (s2 i), sub_self],
        show (ρ σ - 1) (y - up K z) = x by rw [map_sub, fx, sub_zero]; exact q⟩
  have H2 : ∀ x, (ρ σ - 1) x ∈ W ⊓ U (deriv_norm_integral_le_lem_2 L ⁻¹' S) → ∃ e ∈ U (deriv_norm_integral_le_lem_2 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker, ∃ y,
      x - e - (∑ g, ρ g) y ∈ W ⊓ U (deriv_norm_integral_le_lem_2 L ⁻¹' S) := fun x m => by
      obtain ⟨z, q⟩ := complexAnalyticDef_128 x (cyc W complexAnalyticDef_38 x m.1)
      obtain ⟨e, t⟩ := core_arithmetic_eq_lem_10620 S x m.2
      obtain ⟨y, j⟩ := val_exists_lem_54 s1 (fun v => if v ∈ R then 0 else e v - nat_deg_exists_lem v z) k
      have artinGaloisDef_1574 := artin_galois_mem_lem_1144 (algebraMap L K) (show y ∈ V R k from fun v i => (j v (s2 i)).2 (if_pos i) v rfl)
      obtain ⟨_, i, z₃, core_arithmetic_le_lem_3670, i0⟩ := AddSubgroup.mem_sup.1 (submoduleDef_184 (z + y))
      obtain ⟨z₁, core_arithmetic_le_lem_4728, _, ⟨z₂, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 i
      refine ⟨up K z₁, ⟨fun w v => (artin_galois_iff_lem_330 _ w _).2 (core_arithmetic_le_lem_4728 _ v), fx z₁⟩, z₂, ?_⟩
      rw [nN, sub_sub, ← map_add, eq_sub_of_add_eq i0, map_sub, map_add,
        show x - (up K z + up K y - up K z₃) = up K z₃ - (up K z - x + up K y) by abel]
      refine sub_mem (AddSubgroup.mem_comap.1 core_arithmetic_le_lem_3670) ⟨W.add_mem q (abelianHeightsDef_260 artinGaloisDef_1574), fun w v => (em (deriv_norm_integral_le_lem_2 L w ∈ R)).elim (complexAnalyticDef_66 (add_mem q (abelianHeightsDef_260 artinGaloisDef_1574)) w) fun i => ?_⟩
      rw [map_add, map_sub, (r w i).2, (r w i).2, t w v i, (j _ v).1, if_neg i]
      ring
  have key : finrank ℤ ↥(U (deriv_norm_integral_le_lem_2 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (deriv_norm_integral_le_lem_2 L ⁻¹' S))) ≤
      l * finrank ℤ ↥(U (deriv_norm_integral_le_lem_2 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker ⊓ (W ⊓ U (deriv_norm_integral_le_lem_2 L ⁻¹' S))) := complexAnalyticDef p (D := ρ σ - 1) (N := ∑ g, ρ g) (E := U (deriv_norm_integral_le_lem_2 L ⁻¹' S)ᶜ) (V := W ⊓ U (deriv_norm_integral_le_lem_2 L ⁻¹' S)) (by
    rw [sub_add_cancel, ← IsCyclic.image_range_orderOf s, Finset.sum_image (by simpa using pow_injOn_Iio_orderOf), o]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ _) (by
    rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => (map_mul ρ _ _).symm)
    (by rintro _ ⟨x, m, rfl⟩; exact AddSubgroup.sub_mem _ (galois_sum_mem_lem (R := Sᶜ) σ m) m)
    (fun x m => AddSubgroup.mem_inf.2 ⟨sub_mem (complexAnalyticDef_38 σ x m.1) m.1, sub_mem (galois_sum_mem_lem σ m.2) m.2⟩) H1 H2
    fun z => (e2 k).1 (Nat.eq_zero_of_zero_dvd (z ▸ AddSubgroup.index_dvd_of_le (sup_le_sup_left le _)))
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := finrank_eq_lem_100 L
  obtain ⟨f1, f2⟩ := IsCoreArithmeticEqPred1214 (H := U .univ) (up (L := L) K)
  have := (artin_galois_finite_of_inj_lem_4 (inf_le_left : U (deriv_norm_integral_le_lem_2 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (deriv_norm_integral_le_lem_2 L ⁻¹' S)) ≤ _)).1
  have linear_recurrence_eq_lem_486 := ((e2 k).2.ge.trans (artin_galois_finite_of_inj_lem_4 (inf_le_inf_left _ le)).2).trans (key.trans (Nat.mul_le_mul_left l ((artin_galois_finite_of_inj_lem_4 (K := (U .univ).map (up K))
    fun x m => by
      obtain ⟨z, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (u x)).2 fun g => congrArg u (sub_eq_zero.1
        (cyc ⊥ (fun g x q => (congrArg _ q).trans (map_zero _)) x m.1.2 g))
      obtain ⟨y, rfl⟩ : ∃ y : MatrixLinearNs556 L, up K y = x := ⟨mk z fun i => core_arithmetic_ne_zero_lem_16 x (by rw [← q, i, map_zero]), witt_subspace_eq_lem_3356 q⟩
      refine ⟨y, fun v _ => ?_, rfl⟩
      obtain ⟨w, rfl⟩ := artin_galois_exists_lem_802 (algebraMap L K) v
      exact (artin_galois_iff_lem_330 _ w _).1 ((em _).elim (m.2.2 w) (m.1.1 w))).2.trans (Nat.le.intro f2))))
  have linear_recurrence_eq_lem_500 := (finrank_eq_lem_100 K).2 (isTotallyComplex_of_algebra L K)
  rw [← finrank_mul_finrank ℚ L K, d, ← core_arithmetic_eq_lem_20322 ‹_›] at linear_recurrence_eq_lem_500
  nlinarith [p.two_le]

omit [IsGalois L K]
variable (l) in
abbrev IsSumExistsPred : AddSubgroup (MatrixLinearNs556 L) := (nsmulAddMonoidHom l).range
variable (l) in
def IsMultiplicativeSpectrumPoint (a : MatrixLinearNs556 L) (v : CoreArithmeticNs226 L) : Prop := ∃ c, polynomial_rings_eq_lem_1228 v (u (a - l • c) - 1) < polynomial_rings_eq_lem_1228 v l ^ l
theorem artin_galois_exists_of_prime_lem_18 [IsTotallyComplex L] (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) {a : MatrixLinearNs556 L} (n : a ∉ IsSumExistsPred l) (f : R.Finite)
    (r : ∀ v ∉ R, IsMultiplicativeSpectrumPoint l a v ∨ polynomial_rings_eq_lem_1228 v l = 1 ∧ nat_deg_exists_lem v a = 0) : ∃ (k : ℕ) (H : AddSubgroup (CoreArithmeticNs1746 L)), V R k ⊔ IsSumExistsPred l ≤ H.comap val_iff_lem_160 ∧
      (∀ d, l • d ∈ H) ∧ (∀ v, v ∈ R ∨ IsMultiplicativeSpectrumPoint l a v → .single v 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have n' : ∀ b, b ^ l ≠ u a := fun b e => n ⟨mk b fun i => core_arithmetic_ne_zero_lem_16 a (by rw [← e, i, zero_pow p.ne_zero]), witt_subspace_eq_lem_3356 ((witt_subspace_eq_lem_1010 _ _).trans e)⟩
  have i := X_pow_sub_C_irreducible_of_prime p n'
  have z' : (primitiveRoots l L).Nonempty := ⟨ζ, (mem_primitiveRoots p.pos).2 z⟩
  have := Fact.mk p
  obtain ⟨K, _, _, _, _, d, α, e⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (_ : IsGalois L K), finrank L K = l ∧
      ∃ α : K, α ^ l = algebraMap L K (u a) := ⟨(Polynomial.X ^ l - Polynomial.C (u a)).SplittingField, _, .of_module_finite L _, _,
    isGalois_of_isSplittingField_X_pow_sub_C z' i _, finrank_of_isSplittingField_X_pow_sub_C z' i _, _, rootOfSplitsXPowSubC_pow _ _⟩
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have α0 : α ≠ 0 := fun q => core_arithmetic_ne_zero_lem_16 (up K a) (e.symm.trans (by rw [q, zero_pow p.ne_zero]))
  have η : ∀ g : Gal(K/L), (α / g α) ^ l = 1 ∧ (g ≠ 1 → α / g α ≠ 1) := fun g => ⟨by
    rw [div_pow, ← map_pow, e, g.commutes, div_self ((map_ne_zero _).2 (core_arithmetic_ne_zero_lem_16 a))], fun q t => by
    obtain ⟨b, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) α).2 (all (fun _ => mem_zpowers_of_prime_card c q) rfl
      fun h j => (congrArg g j).trans (eq_of_div_eq_one t).symm)
    exact n' b ((algebraMap L K).injective ((map_pow _ _ _).trans e))⟩
  have sp : ∀ w : CoreArithmeticNs226 K, IsMultiplicativeSpectrumPoint l a (deriv_norm_integral_le_lem_2 L w) → MatrixLinearNs718 L w := fun w ⟨b, q⟩ g t => by_contra fun j => by
    obtain ⟨m, m0, h, -⟩ := artin_galois_ne_zero_lem_234 (algebraMap L K) w
    have q := pow_lt_pow_left₀ q zero_le' m0
    rw [← map_pow _ _ l, ← h, ← h, map_sub, map_one, witt_subspace_eq_lem_2216, map_div₀, ← e, witt_subspace_eq_lem_1010, map_pow, ← div_pow, map_pow, map_natCast, map_pow] at q
    obtain ⟨i, -, x, -⟩ := IsMvpolyPolyCoeffNeZeroPred _ (z.map_of_injective (algebraMap L K).injective) p.pos q
    have matrixLinearDef_1624 : ∀ y, polynomial_rings_eq_lem_1228 w (g y) = polynomial_rings_eq_lem_1228 w y := fun y => ((artin_galois_eq_lem_10524 w g).1 y).trans (congrArg (polynomial_rings_eq_lem_1228 · y) t)
    have y := Valuation.map_sub_lt _ x ((matrixLinearDef_1624 _).trans_lt x)
    rw [map_sub g, map_pow g, g.commutes, sub_sub_sub_cancel_right, show ∀ s : L, α / algebraMap L K s - g (α / algebraMap L K s) =
      (α / g α - 1) * g (α / algebraMap L K s) from fun s => by
        rw [map_div₀, g.commutes, sub_mul, one_mul, div_mul_div_cancel₀ ((map_ne_zero g).2 α0)], map_mul, matrixLinearDef_1624,
      artin_galois_lt_lem_298 _ p.ne_zero (matrix_linear_ne_zero_lem_16 _ (q.trans_le (pow_le_one' (abs_le_lem_816 _ l) l))), mul_one] at y
    exact y.not_ge (coeffDef_70 _ p.ne_zero (η g).1 ((η g).2 j))
  obtain ⟨k, H, h1, h2, h3, h4, h5⟩ := artin_galois_mem_lem_526 p d f fun w m => (em (MatrixLinearNs718 L w)).elim MatrixLinearNs718.galois_mem_lem fun q => by
    obtain ⟨r1, r2⟩ := (r _ m).resolve_left fun j => q (sp w j)
    obtain ⟨g, t⟩ := not_forall.1 q
    have matrixLinearDef_1624 : ∀ (h : Gal(K/L)) y, polynomial_rings_eq_lem_1228 w (h y) = polynomial_rings_eq_lem_1228 w y := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 t).2)
      (fun _ => rfl) fun h j y => (((artin_galois_eq_lem_10524 w g).1 _).trans (congrArg (polynomial_rings_eq_lem_1228 · _) (Classical.not_imp.1 t).1)).trans (j y)
    have v1 := artin_galois_lt_lem_298 (polynomial_rings_eq_lem_1228 w) p.ne_zero ((congrArg _ e).trans (MatrixLinearStruct286.1 ((artin_galois_iff_lem_330 _ w a).2 r2)))
    obtain ⟨π, o⟩ := val_exists_lem_54 (Set.finite_singleton w) 1 0
    obtain ⟨j, o'⟩ : ∃ j, ¬ polynomial_rings_eq_lem_1228 w (algebraMap L K (Algebra.trace L K (u π / α ^ j))) < polynomial_rings_eq_lem_1228 w (u π) := not_forall.1 fun x => by
      have := (polynomial_rings_eq_lem_1228 w).map_sum_lt (s := Finset.range l) (f := fun j => algebraMap L K (Algebra.trace L K (u π / α ^ j)) * α ^ j)
        (witt_subspace_ne_zero_lem_48 (core_arithmetic_ne_zero_lem_16 π)) fun j _ => by rw [map_mul, map_pow, v1, one_pow, mul_one]; exact x j
      simp only [trace_eq_sum_automorphisms, Finset.sum_mul, map_div₀, map_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow] at this
      rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun h _ y => by
        rw [← Finset.mul_sum, (mul_eq_zero.1 ((geom_sum_mul _ l).trans (sub_eq_zero.2 (η h).1))).resolve_right
          (sub_ne_zero.2 ((η h).2 y)), mul_zero]) (by simp)] at this
      obtain ⟨m, -, h, -⟩ := artin_galois_ne_zero_lem_234 (algebraMap L K) w
      have := (congrArg _ (map_natCast _ l).symm).trans ((h l).trans ((congrArg (· ^ m) r1).trans (one_pow m)))
      simp_all
    have polynomial_rings_le_lem_1078 := (not_lt.1 o').antisymm (by
      rw [trace_eq_sum_automorphisms]
      exact Valuation.map_sum_le _ fun h _ => by rw [matrixLinearDef_1624, map_div₀, map_pow, v1, one_pow, div_one])
    exact galois_mem_lem (x := mk _ fun y => witt_subspace_ne_zero_lem_48 (core_arithmetic_ne_zero_lem_16 π) (polynomial_rings_le_lem_1078.trans (by rw [y, map_zero, map_zero]))) (card_eq_lem_2.2 (polynomial_rings_le_lem_1078.symm.trans (card_eq_lem_2.1 (o w rfl).1)))
  have core_arithmetic_eq_lem_23628 := fun d => gen (H := H.comap (nsmulAddMonoidHom l)) (d := d) fun v _ => h2 v
  refine ⟨k, H, sup_le h1 (by rintro _ ⟨x, rfl⟩; exact matrix_linear_mem_lem_2396 (H := H) (map_nsmul val_iff_lem_160 l x) (core_arithmetic_eq_lem_23628 _)), core_arithmetic_eq_lem_23628,
    fun v q => q.elim (h3 v) fun q => ?_, h5⟩
  obtain ⟨w, rfl⟩ := artin_galois_exists_lem_802 (algebraMap L K) v
  exact h4 w (sp w q)

end PureShimura.ConvexMeasureNs108
