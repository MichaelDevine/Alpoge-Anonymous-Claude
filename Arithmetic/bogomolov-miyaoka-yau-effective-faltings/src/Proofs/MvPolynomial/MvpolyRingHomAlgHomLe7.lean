module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal22
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly84

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1488
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem mvpoly_aeval_le_lem_7 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have aux_sym_8200 : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact aux_sym_8200.trans (Nat.mul_le_mul_right D this)

private theorem mvpoly_alg_hom_lem_39 {k E T : Type} [Field k] [Field E] [Algebra k E] [CommRing T] [Algebra k T]
    [Algebra E T] [IsScalarTower k E T] {r : ℕ} (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => algebraMap E T (c m)) p := by
  have := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_step_55675 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => algebraMap E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_step_55675, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem aeval_ne_zero_of_mvpoly_lem_9 (S : AuxNs1802) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {b : Fin (S.r + 1)} {v : Fin (S.r + 1) → L} (aux_sym_6589 : S.ω.auxDef_5983 b v)
    (R : MvPolynomial (Fin (S.r + 1)) S.E) (hR : aeval v R ≠ 0) :
    ∃ c : Fin (S.r + 1) → S.E, S.ω.auxDef_5983 b c ∧ aeval c R ≠ 0 ∧ AuxNs2546 S.E v c := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let A := (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let vA : Fin (S.r + 1) → A := fun l => ⟨v l, X l, aeval_X v l⟩
  have h_step_14164 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.E, ((aeval vA p : A) : L) = aeval v p := fun p =>
    (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 A.val vA p).symm
  haveI : Algebra.FiniteType S.E A := Algebra.FiniteType.of_surjective
    (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
  have hRA : aeval vA R ≠ 0 := fun h0 => hR (by rw [← h_step_14164, h0]; rfl)
  obtain ⟨φ, hφ⟩ := AuxNs5230.alg_hom_ne_zero_lem_44 (E := S.E) hRA
  have aux_sym_2720 : AuxNs2546 S.E v fun l => φ (vA l) := by
    intro p hp
    have h1 : aeval vA p = 0 := Subtype.val_injective (by rw [h_step_14164, hp]; rfl)
    rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 φ vA p, h1, map_zero]
  refine ⟨fun l => φ (vA l), ⟨aux_sym_6589.1, ?_, fun i => ?_⟩, by rwa [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5], aux_sym_2720⟩
  · have : vA b = 1 := Subtype.ext aux_sym_6589.2.1
    simp [this]
  · have h := aux_sym_2720 (map (algebraMap S.k S.E) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact aux_sym_6589.2.2 i)
    rwa [aeval_map_algebraMap] at h

private theorem aux_lem_4060 (S : AuxNs1802) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.AuxStruct13 K₀} (hloc : S.aux_sym_2671 Z = Set.univ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.AuxStruct13 L) : Z.AuxNs3351 S.E δ := by
  intro Q e hQ h0
  by_contra aux_sym_8036
  obtain ⟨b, v, aux_sym_6589, h_step_29792⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous δ
  obtain ⟨c, hc, h_step_36346, -⟩ := aeval_ne_zero_of_mvpoly_lem_9 S aux_sym_6589 Q
    (AuxNs5230.aeval_ne_zero_of_mvpoly_lem_2 (AuxNs3590.AuxStruct13.aux_lem_21389 δ) h_step_29792 hQ aux_sym_8036)
  obtain ⟨p, hp⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous hc.2.2
    ⟨b, hc.1, by rw [hc.2.1]; exact one_ne_zero⟩
  have h_step_14199 : Z.AuxNs3351 S.E p := by
    have : p ∈ S.aux_sym_2671 Z := hloc ▸ Set.mem_univ p
    exact this
  exact AuxNs5230.aeval_ne_zero_of_mvpoly_lem_2 hp (AuxNs3590.AuxStruct13.aux_lem_21389 p) hQ h_step_36346 (h_step_14199 Q e hQ h0)

theorem mvpoly_aeval_ne_zero_lem_40 (S : AuxNs1802) {g : ℕ} {θ : S.k} (hS : S.AuxNs3915 g θ) {K₀ : Type} [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.AuxStruct13 K₀} {h_step_41578 : Fin (S.r + 1)}
    {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.auxDef_5983 h_step_41578 ζ) (h_step_8169 : Z.AuxNs346 ζ) (hloc : S.aux_sym_2671 Z = Set.univ)
    {q : MvPolynomial (Fin (S.r + 1)) ℤ} (hq : aux_sym_388 g q) (h_step_1351 : aeval ζ q ≠ 0) {M : Type} [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (Y : S.G.AuxStruct13 M) :
    ∃ P : MvPolynomial (Fin (S.r + 1)) S.E, P.totalDegree ≤ (g + 1) * (g + 1) ∧ aeval ζ P ≠ 0 ∧
      ∀ (s : S.G.AuxStruct13 S.E) (y : Fin (S.r + 1) → S.E), s.AuxNs346 y → y h_step_41578 = 1 → aeval y P ≠ 0 →
        ∃ x, (Y - S.const M s).AuxNs346 x ∧ x h_step_41578 = 1 ∧ aeval x q ≠ 0 := by
  classical
  obtain ⟨_, -, h_step_53332⟩ := hS
  set h_step_43461 : MvPolynomial (Fin (S.r + 1)) S.E := map (algebraMap ℤ S.E) q with h_step_49614
  have h_step_8934 : ∀ {R : Type} [CommRing R] [Algebra S.E R] (y : Fin (S.r + 1) → R), aeval y h_step_43461 = aeval y q :=
    fun y => aeval_map_algebraMap _ _ _
  have h_step_32603 : h_step_43461.totalDegree ≤ g := (Finset.sup_mono (support_map_subset _ q)).trans hq.1
  obtain ⟨aux_sym_7115, h_step_19629, h_step_54528⟩ := mvpoly_aeval_eq_lem_117 h_step_43461 h_step_41578 h_step_43461.totalDegree le_rfl
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := X h_step_41578 * aux_sym_7115 with h_step_49587
  have hQ : Q.IsHomogeneous (1 + h_step_43461.totalDegree) := (isHomogeneous_X S.E h_step_41578).mul h_step_19629
  have h_step_8187 : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y h_step_41578 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [h_step_49587, map_mul, aeval_X, hy, one_mul, h_step_54528 R y hy, h_step_8934]
  have h_step_17208 : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y h_step_41578 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [h_step_49587, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y h_step_41578 ≠ 0 →
      aeval y Q = y h_step_41578 ^ (1 + h_step_43461.totalDegree) * aeval ((y h_step_41578)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← h_step_8187 _ (by simp [hy]), AuxNs6160.aeval_eq_of_mvpoly_lem_114 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  obtain ⟨o, x, hxc, h_step_27892⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous Y
  obtain ⟨x₀, h_step_38206, -, hxx₀⟩ := aeval_ne_zero_of_mvpoly_lem_9 S hxc 1 (by simp)
  obtain ⟨X₀, h_step_36059⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous h_step_38206.2.2
    ⟨o, h_step_38206.1, by rw [h_step_38206.2.1]; exact one_ne_zero⟩
  set W : S.G.AuxStruct13 K₀ := S.const K₀ X₀ - Z with hW
  have hZW : Z.AuxNs3351 S.E W := aux_lem_4060 S hloc W
  obtain ⟨b, v, hvc, h_step_7449⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous W
  have h_step_30632 : ζ b ≠ 0 := hZW.aux_sym_356 h_step_8169 h_step_7449 (by rw [hvc.2.1]; exact one_ne_zero)
  have h_step_85 : Z.AuxNs346 ((ζ b)⁻¹ • ζ) := h_step_8169.smul (inv_ne_zero h_step_30632)
  have h_step_10301 : ((ζ b)⁻¹ • ζ) b = 1 := by simp [h_step_30632]
  have hsub : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) X₀ - W).AuxNs346 ((ζ b)⁻¹ • ζ) := by
    change (S.const K₀ X₀ - (S.const K₀ X₀ - Z)).AuxNs346 _
    rw [sub_sub_cancel]
    exact h_step_85
  have aux_sym_1113 : W.AuxNs3351 S.E Z := hZW.of_intermediate_field_lem_3 h_step_85 h_step_7449 h_step_10301 hvc.2.1
    (AuxNs5230.intermediate_field_le_lem_4 S.G S.homogeneous h_step_7449 X₀ hsub h_step_10301)
  have h_step_39029 : aeval Z.1.rep Q ≠ 0 := AuxNs5230.aeval_ne_zero_of_mvpoly_lem_2 h_step_8169 (AuxNs3590.AuxStruct13.aux_lem_21389 Z) hQ
    (by rw [h_step_8187 ζ hζ.2.1]; exact h_step_1351)
  have hQW : aeval W.1.rep Q ≠ 0 := fun h0 => h_step_39029 (aux_sym_1113 Q _ hQ h0)
  have h_step_41602 : (S.const K₀ X₀).AuxNs346 fun l => algebraMap S.E K₀ (x₀ l) :=
    S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) h_step_36059
  obtain ⟨j, aux_sym_7933, hjl⟩ := S.G.complete K₀ (S.const K₀ X₀) Z _ _ h_step_41602 h_step_8169
  have aux_sym_4289 := S.G.sound K₀ (S.const K₀ X₀) Z _ _ h_step_41602 h_step_8169 j aux_sym_7933 hjl
  have hT : aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E K₀ (x₀ m)) ζ) (S.G.law j l)) Q ≠ 0 :=
    AuxNs5230.aeval_ne_zero_of_mvpoly_lem_2 (AuxNs3590.AuxStruct13.aux_lem_21389 W) aux_sym_4289 hQ hQW
  let aux_sym_4230 : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim (fun m => C (x₀ m)) X) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have h_step_23329 : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t aux_sym_4230 = aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E R (x₀ m)) t) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [aux_sym_4230, aeval_bind₁, AuxNs5230.mvpoly_alg_hom_lem_23]
  obtain ⟨y₀, h_step_15511, h_step_50149, h_step_1425⟩ := aeval_ne_zero_of_mvpoly_lem_9 S hζ aux_sym_4230 (by rw [h_step_23329]; exact hT)
  rw [h_step_23329] at h_step_50149
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_step_50149
  let aux_sym_5734 : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim X fun m => C (y₀ m)) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have h_step_10213 : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t aux_sym_5734 = aeval (fun l => aeval (Sum.elim t fun m => algebraMap S.E R (y₀ m)) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [aux_sym_5734, aeval_bind₁, mvpoly_alg_hom_lem_39]
  have h_step_46159 : aeval x aux_sym_5734 ≠ 0 := by
    intro h0
    have h1 := hxx₀ aux_sym_5734 h0
    rw [h_step_10213] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h_step_50149 h1
  let f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) M := fun l =>
    aeval (Sum.elim (fun m => C (x m)) X) (S.G.law j l)
  let F : MvPolynomial (Fin (S.r + 1)) M := aeval f Q
  have hF : ∀ t : Fin (S.r + 1) → M, aeval t F = aeval (fun l => aeval (Sum.elim x t) (S.G.law j l)) Q := by
    intro t
    have h1 := congrArg (fun φ => φ Q) (comp_aeval (R := S.E) (f := f)
      ((aeval t : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1
    rw [h1]
    congr 2
    funext l
    simp only [f, AuxNs5230.mvpoly_alg_hom_lem_23, Algebra.algebraMap_self, RingHom.id_apply]
  have h_step_29314 : aeval (fun l => algebraMap S.E M (y₀ l)) F ≠ 0 := by
    rw [hF]; rw [h_step_10213] at h_step_46159; exact h_step_46159
  obtain ⟨lam, aux_sym_6910⟩ : ∃ lam : Module.Dual S.E M, lam (aeval (fun l => algebraMap S.E M (y₀ l)) F) ≠ 0 := by
    by_contra! h
    exact h_step_29314 ((Module.forall_dual_apply_eq_zero_iff S.E _).1 h)
  let P : MvPolynomial (Fin (S.r + 1)) S.E := ∑ d ∈ F.support, monomial d (lam (F.coeff d))
  have hP : ∀ y : Fin (S.r + 1) → S.E, aeval y P = lam (aeval (fun l => algebraMap S.E M (y l)) F) := by
    intro y
    conv_rhs => rw [F.as_sum]
    simp only [P, map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    have aux_sym_8200 : (d.prod fun i k => algebraMap S.E M (y i) ^ k) = algebraMap S.E M (d.prod fun i k => y i ^ k) := by
      simp only [Finsupp.prod, map_prod, map_pow]
    rw [aux_sym_8200, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hPdeg : P.totalDegree ≤ F.totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  have h_step_9504 : ∀ l, (S.G.law j l).totalDegree ≤ g := by
    intro l
    obtain ⟨ql, h_step_18431, h_step_47106⟩ := h_step_53332 j l
    rw [← h_step_47106]
    refine (mvpoly_aeval_le_lem_7 (D := 1) _ (fun o => ?_) ql).trans (by simpa using h_step_18431.1)
    rcases o with _ | i
    · simp
    · simp [totalDegree_X]
  have h_step_30869 : ∀ l, (f l).totalDegree ≤ g := by
    intro l
    refine (mvpoly_aeval_le_lem_7 (D := 1) _ (fun i => ?_) _).trans (by simpa using h_step_9504 l)
    rcases i with i | i
    · simp
    · simp [totalDegree_X]
  have h_step_33338 : F.totalDegree ≤ (g + 1) * (g + 1) := by
    refine (mvpoly_aeval_le_lem_7 f h_step_30869 Q).trans ?_
    have h_step_17269 := hQ.totalDegree_le
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨P, hPdeg.trans h_step_33338, fun h0 => aux_sym_6910 (by rw [← hP]; exact h_step_1425 P h0), ?_⟩
  intro s y hs hy1 h_step_33559
  rw [hP, hF] at h_step_33559
  set aux_sym_4028 : Fin (S.r + 1) → M := fun l => aeval (Sum.elim x fun m => algebraMap S.E M (y m)) (S.G.law j l) with h_step_51869
  have h_step_40344 : aeval aux_sym_4028 Q ≠ 0 := fun h0 => h_step_33559 (by rw [h0, map_zero])
  have aux_sym_10642 : aux_sym_4028 h_step_41578 ≠ 0 := fun h0 => h_step_40344 (h_step_17208 aux_sym_4028 h0)
  have h_step_35520 : (S.const M s).AuxNs346 fun l => algebraMap S.E M (y l) :=
    S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E M) hs
  have hXs : (Y - S.const M s).AuxNs346 aux_sym_4028 := S.G.sound M Y (S.const M s) _ _ h_step_27892 h_step_35520 j h_step_41578 aux_sym_10642
  refine ⟨(aux_sym_4028 h_step_41578)⁻¹ • aux_sym_4028, hXs.smul (inv_ne_zero aux_sym_10642), by simp [aux_sym_10642], ?_⟩
  rw [hQs aux_sym_4028 aux_sym_10642] at h_step_40344
  exact right_ne_zero_of_mul h_step_40344

end AuxNs3019.AuxNs3294.AuxNs1488
