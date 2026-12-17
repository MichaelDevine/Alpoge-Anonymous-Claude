import Proofs.WittVector.WittNumberFieldPlaceDefs4
import Proofs.WittVector.WittMvpolyPolyEq33

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
  aux_sym_9190.AuxNs896.AuxNs2998
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section AuxNs2998
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit)
  (c : γ → WittVector p (aux_sym_7932 p)) (n : ℕ) (hn : 0 < n)

private theorem aux_lem_5166 (i : Fin (AuxNs2998.mvpolyPolyListDef (AuxNs2998.polyDef_45 𝓜
    c)).length) :
    Fact (Irreducible (AuxNs2998.mvpolyPolyDef_14 (aux_sym_7932 p) s n (AuxNs2998.polyDef_45 𝓜 c) hn i)) :=
  ⟨AuxNs2998.of_mvpoly_poly_lem_32 (aux_sym_7932 p) s n (AuxNs2998.poly_lem_176 𝓜 c) hn i⟩

private abbrev auxDef_6313 (i : Fin (AuxNs2998.mvpolyPolyListDef (AuxNs2998.polyDef_45 𝓜
    c)).length) : Type :=
  AdjoinRoot (AuxNs2998.mvpolyPolyDef_14 (aux_sym_7932 p) s n (AuxNs2998.polyDef_45 𝓜 c) hn i)

private def algHomDef_236 (i : Fin (AuxNs2998.mvpolyPolyListDef (AuxNs2998.polyDef_45 𝓜 c)).length) :
    AuxNs2998.auxDef_1515 (aux_sym_7932 p) s n →ₐ[aux_sym_7932 p] auxDef_6313 𝓜 c n hn i :=
  ((Algebra.ofId (AuxNs2998.localizationDef_11 (aux_sym_7932 p) s n) (auxDef_6313 𝓜 c n hn i)).restrictScalars (aux_sym_7932
      p)).comp
    (IsScalarTower.toAlgHom (aux_sym_7932 p) (AuxNs2998.auxDef_1515 (aux_sym_7932 p) s n) (AuxNs2998.localizationDef_11 (aux_sym_7932 p) s
        n))

private def wittDef_2 (i : Fin (AuxNs2998.mvpolyPolyListDef (AuxNs2998.polyDef_45 𝓜 c)).length)
    :
    aux_sym_3628 p (Fin s) (auxDef_6313 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then algHomDef_236 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem aux_eq_lem_10963 (i : Fin (AuxNs2998.mvpolyPolyListDef (AuxNs2998.polyDef_45 𝓜
    c)).length) :
    ev (aux_sym_7932 p) (fun _ : Fin s => n) (wittDef_2 𝓜 c n hn i) = algHomDef_236 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, wittDef_2, w.2]
    rfl

private theorem aux_injective_lem_132 (i : Fin (AuxNs2998.mvpolyPolyListDef (AuxNs2998.polyDef_45 𝓜
    c)).length) :
    Function.Injective (algHomDef_236 𝓜 c n hn i) := by
  have := aux_lem_5166 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (AuxNs2998.auxDef_1515 (aux_sym_7932 p) s n) (AuxNs2998.localizationDef_11 (aux_sym_7932 p) s
      n)
  exact (algebraMap (AuxNs2998.localizationDef_11 (aux_sym_7932 p) s n) (auxDef_6313 𝓜 c n hn i)).injective h

private theorem aux_eq_lem_13577 (i : Fin (AuxNs2998.mvpolyPolyListDef (AuxNs2998.polyDef_45 𝓜
    c)).length) :
    AuxNs2998.aux_sym_7692 (wittDef_2 𝓜 c n hn i) = (algHomDef_236 𝓜 c n hn i).comp
        (AuxNs2998.aux_decl_236 (aux_sym_7932 p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [AuxNs2998.aux_sym_7692, wittDef_2, hn, AuxNs2998.aux_decl_236,
        AuxNs2998.auxDef_8925]

private theorem mvpoly_ring_hom_eq_zero_lem (i : Fin (AuxNs2998.mvpolyPolyListDef (AuxNs2998.polyDef_45 𝓜
    c)).length) :
    ((AuxNs2998.mvpolyPolyDef_26 (AuxNs2998.polyDef_45 𝓜 c) i).map
      (AuxNs2998.aux_sym_7692 (wittDef_2 𝓜 c n hn i) :
        MvPolynomial (Fin s) (aux_sym_7932 p) →+* auxDef_6313 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (AuxNs2998.aux_sym_7692 (wittDef_2 𝓜 c n hn i) :
      MvPolynomial (Fin s) (aux_sym_7932 p) →+* auxDef_6313 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (AuxNs2998.mvpolyRingHomAlgHomDef_14 (aux_sym_7932 p) s n hn) := by
    rw [aux_eq_lem_13577]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end AuxNs2998

theorem aux_lem_16251 : AuxNs4726 := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : AuxNs2998.auxDef_7118 𝓜 c = 0
  · refine ⟨0, fun _ => aux_sym_7932 p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' aux_sym_2771 v' h _ => ?_⟩
    exfalso
    have h0 : (aux_sym_416 (AuxNs2998.wittAlgHomDef_2 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [AuxNs2998.coeff_of_mvpoly_lem_3]
      change AuxNs2998.aux_sym_7692 T' (AuxNs2998.auxDef_7118 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := AuxNs2998.polyDef_45 𝓜 c with h_step_34025
  have hq : q.Monic := AuxNs2998.poly_lem_176 𝓜 c
  have inst : ∀ i, Fact (Irreducible (AuxNs2998.mvpolyPolyDef_14 (aux_sym_7932 p) s n q hn i)) :=
      aux_lem_5166 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (auxDef_6313 𝓜 c n hn i))
      (v : aux_sym_3628 p Φ (auxDef_6313 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        AuxNs2342 𝓜 p c (wittDef_2 𝓜 c n hn i) Θ v := fun i =>
    AuxNs2998.coeff_of_eval_lem 𝓜 hM hc _ _
      (by
        rw [aux_eq_lem_13577, AlgHom.comp_apply]
        intro h0
        have h1 : AuxNs2998.aux_decl_236 (aux_sym_7932 p) s n hn (AuxNs2998.auxDef_7118 𝓜 c) = 0 :=
          aux_injective_lem_132 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (AuxNs2998.aux_injective_lem_325 (aux_sym_7932 p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (AuxNs2998.polyDef_45 𝓜 c).map (AuxNs2998.aux_sym_7692 (wittDef_2 𝓜 c n hn
            i) :
            MvPolynomial (Fin s) (aux_sym_7932 p) →+* auxDef_6313 𝓜 c n hn i) =
              (AuxNs2998.mvpolyPolyDef_26 q i * AuxNs2998.aux_sym_9082 q i).map (AuxNs2998.aux_sym_7692
                  (wittDef_2 𝓜 c n hn i) :
                MvPolynomial (Fin s) (aux_sym_7932 p) →+* auxDef_6313 𝓜 c n hn i)
                    by rw [AuxNs2998.eq_of_poly_lem_192 hq i],
          Polynomial.map_mul, Polynomial.eval_mul, mvpoly_ring_hom_eq_zero_lem, zero_mul])
  choose Θ v h_step_23845 aux_sym_2202 using hex
  let G : Option (Fin s) → MvPolynomial Φ (aux_sym_7932 p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have h_step_52963 : ∀ i, mvpolyIdealAevalDef_2 I (AuxNs2998.wittAlgHomDef_2 c (auxDef_6313 𝓜 c n hn i)) :=
      fun i =>
    AuxNs2998.of_mvpoly_ideal_lem_41 (WittVector.map (algebraMap (aux_sym_7932 p) (auxDef_6313 𝓜 c n hn i))) hc
  have aux_sym_1515 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (aux_sym_7932 p) (Fin s)).symm (AuxNs2998.aux_sym_9082 q i))) =
        ((AuxNs2998.aux_sym_9082 q i).map (AuxNs2998.aux_sym_7692 (wittDef_2 𝓜 c n hn j) :
          MvPolynomial (Fin s) (aux_sym_7932 p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (h_step_52963 j) (aux_sym_2202 j).1 (aux_sym_2202 j).2.1 (aux_sym_2202 j).2.2
    have h_step_43722 := (hCe _ _ _ _ _ (h_step_52963 j) (aux_sym_2202 j).1 (aux_sym_2202 j).2.1 (aux_sym_2202 j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (wittDef_2 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff h_step_43722
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, AuxNs2998.mvpoly_alg_hom_of_poly_lem_3]
    rfl
  refine ⟨(AuxNs2998.mvpolyPolyListDef q).length, auxDef_6313 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, wittDef_2 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (aux_sym_7932 p) (Fin s)).symm (AuxNs2998.aux_sym_9082 q i)),
    fun i => ⟨aux_sym_2202 i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [aux_eq_lem_10963]; exact aux_injective_lem_132 𝓜 c n hn i
  · refine (AuxNs2998.mvpoly_aeval_le_lem_16 G hG _).trans ?_
    have hsym := AuxNs2998.mvpoly_le_of_poly_coeff_lem_2 q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [h_step_34025, AuxNs2998.polyDef_45, Polynomial.coeff_map]
        exact (AuxNs2998.mvpoly_le_lem_123 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (aux_sym_7932 p) (Fin s)).symm (AuxNs2998.mvpolyPolyDef_26 q i) ≠ 0 := fun h =>
      (AuxNs2998.poly_lem_118 hq i).ne_zero
        ((optionEquivLeft (aux_sym_7932 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (aux_sym_7932 p) (Fin s)).symm (AuxNs2998.aux_sym_9082 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => AuxNs2998.poly_lem_118 hq k).ne_zero
        ((optionEquivLeft (aux_sym_7932 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← AuxNs2998.eq_of_poly_lem_192 hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [aux_sym_1515]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (h_step_52963 i) (aux_sym_2202 i).1 (aux_sym_2202 i).2.1 (aux_sym_2202 i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, AuxNs2998.mvpoly_ring_hom_of_witt_lem, ←
          Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← AuxNs2998.eq_of_poly_lem_192 hq i, Polynomial.map_mul, Polynomial.derivative_mul,
          Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, h_step_23845 i, mvpoly_ring_hom_eq_zero_lem] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [AuxNs2998.aux_sym_9082, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [h_step_23845 j]
      exact mvpoly_ring_hom_eq_zero_lem 𝓜 c n hn j
  · intro Ω' _ _ T' aux_sym_2771 v' h hinj
    have h_step_5605 : mvpolyIdealAevalDef_2 I (AuxNs2998.wittAlgHomDef_2 c Ω') :=
      AuxNs2998.of_mvpoly_ideal_lem_41 (WittVector.map (algebraMap (aux_sym_7932 p) Ω')) hc
    obtain ⟨h_step_30764, v'', h'', h_step_24810, hv''⟩ := AuxNs2998.aux_lem_28127 𝓜 hM hc hn h
    let μ : AuxNs2998.localizationDef_11 (aux_sym_7932 p) s n →ₐ[aux_sym_7932 p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (AuxNs2998.auxDef_1515 (aux_sym_7932 p) s n) (AuxNs2998.localizationDef_11 (aux_sym_7932 p) s
        n) x) =
        ev (aux_sym_7932 p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (aux_sym_7932 p)
        (fun _ : Fin s => n) T').comp (AuxNs2998.aux_decl_236 (aux_sym_7932 p) s n hn) =
            AuxNs2998.aux_sym_7692 T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, AuxNs2998.aux_decl_236, rename_X, AuxNs2998.aux_sym_7692, aeval_X, ev]
        exact aeval_X _ _
    have h_step_30850 : (q.map (AuxNs2998.aux_sym_7692 T' : MvPolynomial (Fin s) (aux_sym_7932 p) →+* Ω')).eval
        (aux_sym_2771.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (AuxNs2998.mvpoly_ring_hom_of_witt_lem c T' aux_sym_2771 𝓜.W).symm
    rw [← AuxNs2998.prod_eq_of_poly_lem_3 hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h_step_30850
    obtain ⟨i, -, hi⟩ := h_step_30850
    have hcomp : (μ : AuxNs2998.localizationDef_11 (aux_sym_7932 p) s n →+* Ω').comp (AuxNs2998.mvpolyRingHomAlgHomDef_14 (aux_sym_7932 p)
        s n hn) =
        (AuxNs2998.aux_sym_7692 T' : MvPolynomial (Fin s) (aux_sym_7932 p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have aux_sym_5102 : Polynomial.eval₂ (μ : AuxNs2998.localizationDef_11 (aux_sym_7932 p) s n →+* Ω') (aux_sym_2771.coeff 0)
        (AuxNs2998.mvpolyPolyDef_14 (aux_sym_7932 p) s n q hn i) = 0 := by
      rw [AuxNs2998.mvpolyPolyDef_14, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (AuxNs2998.mvpolyPolyDef_14 (aux_sym_7932 p) s n q hn i) μ (aux_sym_2771.coeff 0) aux_sym_5102
    have h_step_42699 : ∀ x, χ (algHomDef_236 𝓜 c n hn i x) = ev (aux_sym_7932 p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of aux_sym_5102
    have h_step_40132 : χ (AdjoinRoot.root _) = aux_sym_2771.coeff 0 := AdjoinRoot.lift_root aux_sym_5102
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω') ∘
        AuxNs2998.wittAlgHomDef_2 c (auxDef_6313 𝓜 c n hn i) = AuxNs2998.wittAlgHomDef_2 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω') ∘ wittDef_2 𝓜 c n hn i =
        AuxNs2998.wittCoeffDef_8 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, wittDef_2, AuxNs2998.wittCoeffDef_8]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, h_step_42699, ev]
        exact aeval_X _ _
      · simp [hk]
    have h_step_27571 := AuxNs2998.of_ring_hom_lem_58 𝓜 (WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω'))
        (aux_sym_2202 i)
    rw [hP, hT] at h_step_27571
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (aux_sym_7932 p) Ω').injective p
    have h_step_37797 : WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω') (Θ i) = h_step_30764 := by
      refine AuxNs2998.eq_of_witt_poly_lem (𝓜.W.map (aux_sym_416 (AuxNs2998.wittAlgHomDef_2 c Ω')
          (AuxNs2998.wittCoeffDef_8 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact h_step_27571.2.1
      · rw [WittVector.map_coeff, h_step_23845 i, h_step_24810]
        exact h_step_40132.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ h_step_5605 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have h_step_3236 : WittVector.map (χ : auxDef_6313 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← h_step_37797]
      exact h_step_27571.2.2 f
    rw [← hv'' f j hj, ← h_step_3236, WittVector.map_coeff]
    rfl

end aux_sym_4781.aux_sym_9190.AuxNs896
