module
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom15
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom28
public import Proofs.MvPolynomial.MvpolyPolyAlgHomMem
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomLe4
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomLe6
public import Proofs.MvPolynomial.MvpolyAlgHomOption3
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq7
public import Proofs.Derivation.DerivationMvpolyAlgHom12
public import Proofs.MvPolynomial.MvpolyPolyRingHomIff2
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3869
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aeval_of_mvpoly_lem_99 {S : AuxNs1802} {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R]
    [IsScalarTower S.k S.E R] (aux_sym_8218 : Fin (S.r + 1) → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (u : Fin (S.r + 1) → R) :
    aeval u (aeval (Sum.elim X fun i => C (aux_sym_8218 i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E R (aux_sym_8218 i)) P := by
  rw [← AlgHom.restrictScalars_apply S.k, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

theorem aux_lem_11145 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) {S : AuxNs1802} {g M : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) (h_step_56129 : g ≤ M) {q : S.G.AuxStruct13 S.E} {aux_sym_10624 : Fin (S.r + 1) → S.E} (hq : q.AuxNs346 aux_sym_10624)
    (hxq : ∀ l, aux_sym_6190 M fun _ : Unit => aux_sym_10624 l) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : e o = 1)
    (h0 : (0 : S.G.AuxStruct13 S.E).AuxNs346 e) (l : Fin (S.r + 1)) : aux_sym_6190 (G^[2] M) fun _ : Unit => e l := by
  classical
  obtain ⟨_, ⟨-, ⟨μ, hμ0, h_step_34433, h_step_37279⟩, -⟩, hL⟩ := hS
  obtain ⟨j, l', hj⟩ := S.G.complete S.E q q aux_sym_10624 aux_sym_10624 hq hq
  have hz : (q - q).AuxNs346 fun l => aeval (Sum.elim aux_sym_10624 aux_sym_10624) (S.G.law j l) := S.G.sound S.E q q aux_sym_10624 aux_sym_10624 hq hq j l' hj
  rw [sub_self] at hz
  obtain ⟨u, hu, h_step_12282⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 h0 hz
  choose qq hqb h_step_12378 using hL
  set W : Option (Fin (S.r + 1)) → S.E := fun p => Option.elim p (algebraMap S.k S.E θ) aux_sym_10624 with h_step_33335
  have aux_sym_1515 : ∀ l, aeval (Sum.elim aux_sym_10624 aux_sym_10624) (S.G.law j l) =
      aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) := by
    intro l
    rw [alg_hom_aeval_of_mvpoly_lem S (h_step_12378 j l), aeval_rename]
    refine congrArg (fun f => aeval f (qq j l)) (funext fun p => ?_)
    rcases p with _ | (i | i) <;> rfl
  have hW : ∀ p, aux_sym_6190 M fun _ : Unit => W p := by
    rintro (_ | i)
    · refine ⟨μ, hμ0, h_step_34433.mono h_step_56129, ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [h_step_37279, map_zero] at h1
      exact h1
    · exact hxq i
  have hB : ∀ l, aux_sym_388 M (rename (Option.map (Sum.elim id id)) (qq j l)) := fun l =>
    ((aux_lem_31905 _ (Option (Fin (S.r + 1))) g g (qq j l) (qq j l)).2.2.2.2.2.2.2.2.2.1 (hqb j l) _).mono h_step_56129
  have hlo : aeval (Sum.elim aux_sym_10624 aux_sym_10624) (S.G.law j o) = u := by
    have := congrFun h_step_12282 o
    simp only [Pi.smul_apply, smul_eq_mul, he, mul_one] at this
    exact this
  have h_step_16731 : e l = aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) /
      aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) := by
    rw [← aux_sym_1515, ← aux_sym_1515, hlo]
    have := congrFun h_step_12282 l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hu]
  have hB0 : aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) ≠ 0 := by rw [← aux_sym_1515, hlo]; exact hu
  rw [h_step_16731]
  exact aeval_of_mvpoly_lem_68 hG hT W hW (hB l) (hB o) hB0

theorem mvpoly_alg_hom_le_lem_5 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (h_step_15831 : AuxNs3687 G) (h_step_12641 : mvpolyPolyFinsetDef_24 G)
    (aux_sym_8237 : mvpolyFinsetCardDef_9 G) (S : AuxNs1802) {g : ℕ} {θ : S.k} (hA : S.AuxNs87 g θ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.AuxStruct13 L} {h_step_20190 : Fin (S.r + 1)}
    {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))} (hδ : S.AuxNs3565 g δ h_step_20190 b T)
    {H : AddSubgroup (S.G.AuxStruct13 S.E)} (hH : S.aux_sym_2671 δ = H) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E}
    (he : S.ω.auxDef_5983 o e) (h0 : (0 : S.G.AuxStruct13 S.E).AuxNs346 e) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω) (_ : IsScalarTower S.k S.E Ω)
      (Z Φ : S.G.AuxStruct13 Ω) (ζ : Fin (S.r + 1) → Ω) (n N : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
      (V : Finset S.E), Z.AuxNs346 ζ ∧ ζ o = 1 ∧ S.aux_sym_2671 Z = Set.univ ∧ 0 < n ∧ n ≤ G^[5] g ∧
      AuxNs6548 (G^[3 * n + 30] g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      (∀ l, eval e (f l) = e l) ∧ Φ.AuxNs346 (fun l => aeval ζ (f l)) ∧
      S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (Φ - n • Z) ∧
      ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Z = Z + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hS : S.AuxNs3915 g θ := hA.1
  have hr : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  obtain ⟨K₀, _, _, _, _, Z, h_step_41578, ζ, T₀, aux_sym_5944, h_step_18853, hgen⟩ := aux_lem_9777 S hA
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  set h_step_53795 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z with h_step_28354
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  have h_step_36913 : h_step_53795.AuxNs346 ξ := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) aux_sym_5944.2.1
  have h_step_31112 : S.aux_sym_2671 h_step_53795 = Set.univ := by
    have h := S.eq_of_alg_hom_lem_17 (IsScalarTower.toAlgHom S.E K₀ Ω) Z
    rw [h_step_18853] at h
    exact h
  obtain ⟨n, Ψ, o', y, aux_sym_1930, h_step_22317, aux_sym_446, hinv, hy, h_step_6933, aux_sym_3988⟩ := aux_lem_23307 hG hT h_step_12641 S hS aux_sym_5944 h_step_18853 hδ hH Ω
  set m₁ := G^[3 * n + 10] g with hm₁
  have h_step_21089 : g ≤ m₁ := hG.aux_sym_582 _ g
  have hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ hσ
    refine hinv σ 0 H.zero_mem ?_
    rw [map_zero, add_zero]
    have h1 := S.G.aux_lem_17408 S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_step_36913
    have h2 : (fun l => ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) (ξ l)) = ξ := funext fun l => hσ l
    rw [h2] at h1
    exact AuxNs3590.AuxStruct13.AuxNs346.ext h1 h_step_36913
  obtain ⟨κ, _, c, d, A, -, hc, h_step_51502, h_step_17840, h_step_39833⟩ := mvpoly_alg_hom_le_of_finset_lem hG hT aux_sym_8237 S h_step_21089 hr aux_sym_5944 Ω hy h_step_6933 aux_sym_3988 hfix
  set a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => aeval (Sum.elim X fun i => C (c i)) (A l)
    with ha
  have h_step_42535 : Ψ.AuxNs346 fun l => aeval ξ (a l) := by simpa only [ha, mvpoly_alg_hom_lem_8] using h_step_39833
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, aeval ξ (a l₀) ≠ 0 := by
    by_contra h
    exact h_step_42535.aux_sym_356 (funext fun l => not_not.1 fun h' => h ⟨l, h'⟩)
  set m₂ := G^[6] m₁ with hm₂
  have h_step_43505 : g ≤ m₂ := h_step_21089.trans (hG.aux_sym_582 6 m₁)
  have hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) (A l₀) ≠ 0 := by
    intro h_step_51736
    apply hl₀
    rw [ha, mvpoly_alg_hom_lem_8]
    have h1 : (Sum.elim ξ fun i => algebraMap S.E Ω (c i)) =
        algebraMap K₀ Ω ∘ Sum.elim ζ fun i => algebraMap S.E K₀ (c i) := by
      funext s
      rcases s with i | i
      · rfl
      · simp [IsScalarTower.algebraMap_apply S.E K₀ Ω]
    rw [h1, aeval_algebraMap_apply, h_step_51736, map_zero]
  obtain ⟨q, aux_sym_10624, -, hq, h_step_415, h_step_33402⟩ := aeval_ne_zero_of_mvpoly_alg_hom_lem hG hT h_step_15831 S h_step_43505 (hr.trans h_step_43505) aux_sym_5944 c hc (A l₀) (h_step_51502 l₀) hF0
  have h_step_50410 : eval aux_sym_10624 (a l₀) ≠ 0 := by
    rw [← coe_aeval_eq_eval]
    change aeval aux_sym_10624 (aeval (Sum.elim X fun i => C (c i)) (A l₀) : MvPolynomial (Fin (S.r + 1)) S.E) ≠ 0
    rw [mvpoly_alg_hom_lem_8]
    simpa using h_step_33402
  have h_step_1054 : h_step_53795.AuxNs3351 S.E (0 : S.G.AuxStruct13 S.E) := by
    have : (0 : S.G.AuxStruct13 S.E) ∈ S.aux_sym_2671 h_step_53795 := by rw [h_step_31112]; trivial
    exact this
  have he1 : e o = 1 := he.2.1
  have h_step_52872 : ξ o ≠ 0 := AuxNs3590.AuxStruct13.AuxNs3351.aux_sym_356 h_step_1054 h_step_36913 h0 (by rw [he1]; exact one_ne_zero)
  set aux_sym_10063 : Fin (S.r + 1) → Ω := (ξ o)⁻¹ • ξ with h_step_16860
  have h_step_46888 : h_step_53795.AuxNs346 aux_sym_10063 := h_step_36913.smul (inv_ne_zero h_step_52872)
  have h_step_33866 : aux_sym_10063 o = 1 := by simp [h_step_16860, h_step_52872]
  have h_step_23141 : Ψ.AuxNs346 fun l => aeval aux_sym_10063 (a l) := by
    have h1 : (fun l => aeval aux_sym_10063 (a l)) = ((ξ o)⁻¹ ^ d) • fun l => aeval ξ (a l) := by
      funext l
      rw [h_step_16860, aeval_eq_of_mvpoly_lem_114 (h_step_17840 l)]
      rfl
    rw [h1]
    exact h_step_42535.smul (pow_ne_zero _ (inv_ne_zero h_step_52872))
  obtain ⟨j₀, i₀, aux_sym_1391⟩ := S.G.complete S.E (0 : S.G.AuxStruct13 S.E) q e aux_sym_10624 h0 hq
  set aux_sym_8218 : Fin (S.r + 1) → S.E := fun i => aeval (Sum.elim e aux_sym_10624) (S.G.law j₀ i) with h_step_9736
  have h_step_41806 : (0 - q).AuxNs346 aux_sym_8218 := S.G.sound S.E (0 : S.G.AuxStruct13 S.E) q e aux_sym_10624 h0 hq j₀ i₀ aux_sym_1391
  obtain ⟨j₁, i₁, hj₁⟩ := S.G.complete S.E (0 : S.G.AuxStruct13 S.E) (0 - q) e aux_sym_8218 h0 h_step_41806
  set w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun l => aeval (Sum.elim X fun i => C (aux_sym_8218 i)) (S.G.law j₁ l) with hw
  have hwe : ∀ l, eval e (w l) = aeval (Sum.elim e aux_sym_8218) (S.G.law j₁ l) := fun l => by
    have h := aeval_of_mvpoly_lem_99 (R := S.E) aux_sym_8218 (S.G.law j₁ l) e
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  have h_step_12378 : q.AuxNs346 fun l => eval e (w l) := by
    have h1 : (0 - (0 - q)).AuxNs346 fun l => aeval (Sum.elim e aux_sym_8218) (S.G.law j₁ l) :=
      S.G.sound S.E (0 : S.G.AuxStruct13 S.E) (0 - q) e aux_sym_8218 h0 h_step_41806 j₁ i₁ hj₁
    rw [sub_sub_cancel] at h1
    simpa only [hwe] using h1
  obtain ⟨u₀, h_step_22970, hwx⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hq h_step_12378
  obtain ⟨h_step_30385, h_step_6524⟩ := alg_hom_exists_of_intermediate_field_lem S aux_sym_5944.1 aux_sym_5944.2.1 hgen h_step_18853 Ω q
  have h_step_13026 : (S.G.map S.homogeneous ((h_step_30385 : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_step_53795).AuxNs346
      fun l => aeval aux_sym_10063 (w l) := by
    rw [h_step_6524]
    have aux_sym_8036 : aeval aux_sym_10063 (w i₁) ≠ 0 := fun h' =>
      hj₁ (by rw [← hwe i₁]; exact AuxNs828.aux_sym_8031 S h_step_46888 h0 h_step_33866 he1 h_step_1054 h')
    have hc' : (S.const Ω (0 - q)).AuxNs346 fun i => algebraMap S.E Ω (aux_sym_8218 i) :=
      S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) h_step_41806
    have h1 : (h_step_53795 - S.const Ω (0 - q)).AuxNs346
        fun l => aeval (Sum.elim aux_sym_10063 fun i => algebraMap S.E Ω (aux_sym_8218 i)) (S.G.law j₁ l) :=
      S.G.sound Ω h_step_53795 _ aux_sym_10063 _ h_step_46888 hc' j₁ i₁ (by rw [← aeval_of_mvpoly_lem_99]; exact aux_sym_8036)
    have h2 : h_step_53795 - S.const Ω (0 - q) = h_step_53795 + S.const Ω q := by rw [map_sub, map_zero]; abel
    rw [h2] at h1
    simpa only [hw, aeval_of_mvpoly_lem_99] using h1
  have h_step_48360 := AuxNs828.aeval_of_mvpoly_alg_hom_lem_4 S h_step_46888 (h_step_30385 : Ω →ₐ[S.E] Ω) h_step_13026 h_step_17840 h_step_23141
  obtain ⟨J₀, h_step_50532, -, h_step_7615⟩ := AuxNs828.mvpoly_aeval_ne_zero_lem_42 S h_step_46888 h_step_33866 h0 he1 h_step_1054
  have h_step_49562 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [eval_eq_of_mvpoly_lem_23 hwx (h_step_17840 l₀)]
    exact mul_ne_zero (pow_ne_zero _ h_step_22970) h_step_50410
  obtain ⟨h_step_21384, h_step_44388, h_step_11338⟩ := h_step_50532 _ _ h_step_48360 l₀ (hΛ l₀) h_step_49562
  set v : Fin (S.r + 1) → S.E := fun m => eval e (bind₁ w (a m)) with aux_sym_6589
  obtain ⟨j₂, i₂, hj₂⟩ := S.G.complete S.E h_step_21384 h_step_21384 v v h_step_44388 h_step_44388
  have h_step_45611 : (h_step_21384 - h_step_21384).AuxNs346 fun l => aeval (Sum.elim v v) (S.G.law j₂ l) :=
    S.G.sound S.E h_step_21384 h_step_21384 v v h_step_44388 h_step_44388 j₂ i₂ hj₂
  rw [sub_self] at h_step_45611
  obtain ⟨μ₀, hμ₀, h_step_23756⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 h0 h_step_45611
  have hv' : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e aux_sym_8218) (S.G.law j₁ l')) c) (A m) := by
    intro m
    have h1 : v m = aeval (fun i => eval e (w i)) (a m) := by
      rw [aux_sym_6589]
      exact (aeval_bind₁ e w (a m))
    rw [h1, ha]
    simp only
    rw [mvpoly_alg_hom_lem_8]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact hwe i
    · simp
  set W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E :=
    fun p => Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim aux_sym_10624 e)) with hW
  obtain ⟨U, h_step_35108, h_step_19339, h_step_11143⟩ := aux_lem_6323 S hS h_step_43505 (by omega) c A h_step_51502 j₀ j₁ j₂ aux_sym_10624 e aux_sym_8218 v
    (fun _ => rfl) hv' W (fun _ => rfl)
  have hinner : ∀ (R : Type) [Field R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (x : Fin (S.r + 1) → R), (fun m => aeval (Sum.elim (fun l' => aeval (Sum.elim x fun i => algebraMap S.E R (aux_sym_8218 i))
        (S.G.law j₁ l')) fun i => algebraMap S.E R (c i)) (A m)) = fun m => aeval x (bind₁ w (a m)) := by
    intro R _ _ _ _ x
    funext m
    rw [aeval_bind₁, ha]
    simp only
    rw [mvpoly_alg_hom_lem_8]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact (aeval_of_mvpoly_lem_99 aux_sym_8218 _ x).symm
    · rfl
  have h_step_27866 : ∀ l, aeval (Sum.elim e W) (U l) = μ₀ * e l := by
    intro l
    have h1 := h_step_11143 S.E e l
    rw [hinner S.E e] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    have h2 := congrFun h_step_23756 l
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    exact h1
  obtain ⟨aux_sym_2916, h_step_46195, h_step_17975⟩ := h_step_19339 o
  have h_step_16591 : aeval W aux_sym_2916 = μ₀ := by rw [h_step_17975, h_step_27866 o, he1, mul_one]
  set M := G^[8] m₂ with hM
  have h_step_29270 : m₂ ≤ M := hG.aux_sym_582 8 m₂
  have h_step_16719 : ∀ l, aux_sym_6190 M fun _ : Unit => e l := by
    intro l
    have h := aux_lem_11145 hG hT hS (h_step_43505.trans (hG.aux_sym_582 6 m₂)) hq h_step_415 he1 h0 l
    rw [← Function.iterate_add_apply] at h
    exact h
  have hWs : ∀ p, aux_sym_6190 M fun _ : Unit => W p := by
    rintro (_ | (i | (i | i)))
    · obtain ⟨_, ⟨-, ⟨μ, hμ0, h_step_34433, h_step_37279⟩, -⟩, -⟩ := hS
      refine ⟨μ, hμ0, h_step_34433.mono (h_step_43505.trans h_step_29270), ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [h_step_37279, map_zero] at h1
      exact h1
    · exact (hc i).mono h_step_29270
    · exact (h_step_415 i).mono (hG.aux_sym_3857 (by norm_num) le_rfl)
    · exact h_step_16719 i
  have aux_sym_8203 : 5 * m₂ ^ 4 ≤ M := by
    have h1 : m₂ ≤ G^[1] m₂ + 2 := by have := hG.aux_sym_582 1 m₂; omega
    have h2 : 4 ≤ G^[1] m₂ + 2 := by have := hG.aux_le_lem_2123 m₂; simp only [Function.iterate_one]; omega
    have h3 : m₂ ^ 4 ≤ G^[2] m₂ := hG.aux_le_lem_7996 h1 h2
    have h4 : 5 ≤ G^[2] m₂ := le_trans (by norm_num) (hG.aux_le_lem_4309 m₂)
    exact (hG.aux_sym_351 h4 h3).trans (hG.aux_sym_3857 (by norm_num) le_rfl)
  have hrM : S.r + 1 ≤ M := hr.trans (h_step_43505.trans h_step_29270)
  obtain ⟨N, f, V₀, h_step_47763, h_step_6581, hfh, h_step_24591⟩ := mvpoly_alg_hom_eq_lem_56 hG hT W hWs U (fun l => (h_step_35108 l).mono aux_sym_8203) hrM
    (h_step_46195.mono aux_sym_8203) (by rw [h_step_16591]; exact hμ₀) o
  have hfe : ∀ l, eval e (f l) = e l := by
    intro l
    have h := h_step_24591 S.E e he1 l
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' : eval e (f l) = (aeval W aux_sym_2916)⁻¹ * aeval (Sum.elim e W) (U l) := h
    rw [h', h_step_16591, h_step_27866 l, inv_mul_cancel_left₀ hμ₀]
  set Φ := S.G.map S.homogeneous ((h_step_30385 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - S.const Ω h_step_21384 with hΦ
  have h_step_10916 : (S.const Ω h_step_21384).AuxNs346 fun m => algebraMap S.E Ω (v m) :=
    S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) h_step_44388
  have h_step_29112 : ∀ l, aeval (Sum.elim aux_sym_10063 fun p => algebraMap S.E Ω (W p)) (U l) =
      aeval (Sum.elim (fun m => aeval aux_sym_10063 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
    intro l
    have h := h_step_11143 Ω aux_sym_10063 l
    rw [hinner Ω aux_sym_10063] at h
    exact h
  have hUo : aeval (Sum.elim aux_sym_10063 fun p => algebraMap S.E Ω (W p)) (U o) ≠ 0 := by
    intro h'
    have h'' : aeval aux_sym_10063 (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) = 0 := by
      rw [mvpoly_alg_hom_lem_8]
      exact h'
    have h2 := AuxNs828.aux_sym_8031 S h_step_46888 h0 h_step_33866 he1 h_step_1054 h''
    have h3 : eval e (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) =
        aeval (Sum.elim e W) (U o) := by
      have := mvpoly_alg_hom_lem_8 (K := S.E) W (U o) e
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      exact this
    rw [h3, h_step_27866 o, he1, mul_one] at h2
    exact hμ₀ h2
  have h_step_7447 : Φ.AuxNs346 fun l =>
      aeval (Sum.elim (fun m => aeval aux_sym_10063 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) :=
    S.G.sound Ω _ _ _ _ h_step_48360 h_step_10916 j₂ o (by rw [← h_step_29112]; exact hUo)
  have h_step_15663 : Φ.AuxNs346 fun l => aeval aux_sym_10063 (f l) := by
    have h1 : (fun l => aeval aux_sym_10063 (f l)) = (algebraMap S.E Ω μ₀)⁻¹ • fun l =>
        aeval (Sum.elim (fun m => aeval aux_sym_10063 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
      funext l
      rw [h_step_24591 Ω aux_sym_10063 h_step_33866 l, h_step_16591, map_inv₀, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact h_step_29112 l
    rw [h1]
    exact h_step_7447.smul (inv_ne_zero ((map_ne_zero _).2 hμ₀))
  have h_step_13301 := of_alg_hom_lem_128 S (H : Set (S.G.AuxStruct13 S.E)) (h_step_30385 : Ω →ₐ[S.E] Ω) aux_sym_446
  have h_step_41743 : S.G.map S.homogeneous ((h_step_30385 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • h_step_53795 - Ψ) =
      n • h_step_53795 + n • S.const Ω q - S.G.map S.homogeneous ((h_step_30385 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ := by
    rw [map_sub, map_nsmul, h_step_6524, smul_add]
  set X₁ := S.G.map S.homogeneous ((h_step_30385 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - n • h_step_53795 - n • S.const Ω q with hX₁
  have h_step_26121 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) X₁ := by
    have h1 := AuxNs6488.MvpolyPolyNs65.aux_lem_31734 S H
      (aux_lem_5266 S (H : Set (S.G.AuxStruct13 S.E)) (K := Ω) H.zero_mem) h_step_13301
    have h2 : S.const Ω 0 - S.G.map S.homogeneous ((h_step_30385 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • h_step_53795 - Ψ) = X₁ := by
      rw [h_step_41743, map_zero, hX₁]
      abel
    rwa [h2] at h1
  have h_step_44086 := mem_of_mvpoly_aeval_lem_2 h_step_50532 h_step_46888 h0 (hΛ o) he1
  have h_step_43330 := mem_of_mvpoly_aeval_lem_6 h_step_50532 q
  have hJX : (X₁, h_step_21384 - n • q) ∈ J₀ := by
    have := J₀.sub_mem (J₀.sub_mem h_step_11338 (J₀.nsmul_mem h_step_44086 n)) (J₀.nsmul_mem h_step_43330 n)
    simpa [Prod.smul_mk, Prod.mk_sub_mk, hX₁] using this
  have hmem : h_step_21384 - n • q ∈ H := aux_mem_lem_2679 hH h_step_26121 (h_step_7615 _ _ hJX)
  have h_step_38818 : S.mvpolyAevalDef_87 (H : Set (S.G.AuxStruct13 S.E)) (Φ - n • h_step_53795) := by
    have h1 := AuxNs6488.MvpolyPolyNs65.aux_lem_31734 S H h_step_26121
      (aux_lem_5266 S (H : Set (S.G.AuxStruct13 S.E)) (K := Ω) hmem)
    have h2 : X₁ - S.const Ω (h_step_21384 - n • q) = Φ - n • h_step_53795 := by
      rw [hX₁, hΦ, map_sub, map_nsmul]
      abel
    rwa [h2] at h1
  have hinv' : ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω,
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_step_53795 = h_step_53795 + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
    intro s hs
    obtain ⟨σs, h_step_34880⟩ := alg_hom_exists_of_intermediate_field_lem S aux_sym_5944.1 aux_sym_5944.2.1 hgen h_step_18853 Ω s
    refine ⟨σs, h_step_34880, ?_⟩
    have h_step_46355 : S.G.map S.homogeneous ((h_step_30385.symm : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_step_53795 = h_step_53795 - S.const Ω q := by
      have h := AuxNs828.alg_hom_lem_5 S h_step_30385 h_step_53795
      rw [h_step_6524, map_add, AuxNs828.aux_lem_347] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((h_step_30385.trans (σs.trans h_step_30385.symm) : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k) h_step_53795 = h_step_53795 + S.const Ω s := by
      rw [AuxNs828.alg_hom_lem_164, h_step_6524, AuxNs828.alg_hom_lem_164, map_add, h_step_34880, AuxNs828.aux_lem_347, map_add,
        map_add, h_step_46355, AuxNs828.aux_lem_347, AuxNs828.aux_lem_347]
      abel
    have h := hinv _ s hs hconj
    simp only [AuxNs828.alg_hom_lem_164] at h
    have h' := congrArg (S.G.map S.homogeneous ((h_step_30385 : Ω →ₐ[S.E] Ω).restrictScalars S.k)) h
    rw [AuxNs828.aux_eq_lem_15723] at h'
    rw [hΦ, map_sub, h', AuxNs828.aux_lem_347]
  have h_step_44576 : AuxNs6548 M (Finset.univ.image e) := by
    refine ⟨(Finset.card_image_le.trans (by simp)).trans hrM, fun t ht => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
    exact h_step_16719 l
  have h_step_22935 := h_step_47763.aux_lem_9 h_step_44576
  have hbound : G^[3] M + M ≤ G^[3 * n + 30] g := by
    have h1 : G^[3] M + M ≤ G^[4] M := hG.aux_sym_266 le_rfl (hG.aux_sym_582 3 M)
    have h2 : G^[4] M = G^[4 + (8 + (6 + (3 * n + 10)))] g := by
      simp only [hM, hm₂, hm₁, Function.iterate_add_apply]
    rw [h2] at h1
    exact h1.trans (hG.aux_sym_3857 (by omega) le_rfl)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, h_step_53795, Φ, aux_sym_10063, n, N, f,
    V₀ ∪ Finset.univ.image e, h_step_46888, h_step_33866, h_step_31112, aux_sym_1930, h_step_22317, h_step_22935.mono hbound, fun l =>
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)),
        fun α => Finset.mem_union_left _ (h_step_6581 l α)⟩, hfh, hfe, h_step_15663, h_step_38818, hinv'⟩

end AuxNs3019.AuxNs3294.AuxNs3869
