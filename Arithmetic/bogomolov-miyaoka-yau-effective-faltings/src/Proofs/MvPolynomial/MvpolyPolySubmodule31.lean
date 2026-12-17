module
public import Proofs.MvPolynomial.MvpolyPolyIdeal34
public import Proofs.MvPolynomial.MvpolyPolyRingHomLt2
public import Proofs.MvPolynomial.MvpolyPolyRingHom40
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomIff
public import Proofs.MvPolynomial.MvpolyLe2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs1790

theorem aux_lem_30984 : AuxNs1790 := by
  intro G G' aux_sym_5952 hT hN _ g ι τ E Ω _ _ _ _ _ _ _ _ v w hcard aux_sym_6589 hw
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have h_step_4500 : AuxNs32.AuxNs263 G := hT.1
  obtain ⟨-, h_step_50180, -, -, -, h_step_53547, -, -, -, -, hInt, -⟩ := hT.1
  have hG : aux_sym_8606 G := aux_sym_5952.1
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029, aux_sym_1136, h_step_54903, aux_sym_3650, aux_sym_10300, aux_sym_6889⟩ := aux_sym_5639 aux_sym_5952 g
  have h_step_40784 : ∀ {a b : ℕ}, a ≤ b → G a ≤ G b := fun h => hG.1 h
  have mono : ∀ {a b : ℕ} {x : Ω}, a ≤ b → aux_sym_9536 a v x → aux_sym_9536 b v x :=
    fun hab h => AuxNs1488.aux_lem_7501 h hab
  have hι : Fintype.card ι ≤ g := by omega
  have hτ : Fintype.card τ ≤ g := by omega
  have h_step_41411 : AlgebraicIndependent ℚ v := (aux_iff_lem_1309 v).1 aux_sym_6589
  let B : AuxNs1828 := { K := Ω, τ := τ, y := v, indep := h_step_41411 }
  let c : Empty → Ω := Empty.elim
  have h_step_2264 : ∀ m, g ≤ m → B.AuxStruct302 m c := fun m hm => ⟨by simp only [B]; omega, by simp, fun l => l.elim⟩
  have h_step_3621 : ∀ m, g ≤ m → B.AuxStruct302 m w := fun m hm => ⟨by simp only [B]; omega, by omega, fun l => mono hm (hw l)⟩
  obtain ⟨r, h_step_2559, h_step_19606, h_step_34651, h_step_48720⟩ := hN B g Empty ι c w (h_step_2264 g le_rfl) (h_step_3621 g le_rfl)
  set y : Fin r → Ω := fun k => ∑ i, (h_step_2559 k i : Ω) * w i
  have hr : r ≤ G g := by simpa using h_step_19606.2.1
  have h_step_49566 : AlgebraicIndependent ℚ y := aux_lem_19907 h_step_34651
  have h_step_40408 : AlgebraicIndependent E y := (aux_iff_lem_1309 y).2 h_step_49566
  obtain ⟨ρ, hρ⟩ := ring_hom_alg_hom_eq_lem_21 E Ω
  have h_step_26873 : ∀ k, ∃ a : ι → Ω, (∀ j, a j ∈ gen c ∧ aux_sym_9536 (G (G g)) v (a j)) ∧ y k = ∑ j, a j * w j := by
    intro k
    refine h_step_53547 B (G g) Empty ι c w (y k) (h_step_2264 _ aux_sym_8407) (h_step_3621 _ aux_sym_8407) (h_step_19606.2.2 k) ?_
    have e : y k = ∑ i, ((h_step_2559 k i : gen c)) • w i := by
      simp [y, Algebra.smul_def]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose a ha hya using h_step_26873
  let ℓ : Fin r → ι → E := fun k j => ρ ⟨a k j, (ha k j).1⟩
  have hℓ : ∀ k, y k = ∑ i, algebraMap E Ω (ℓ k i) * w i := fun k => by
    rw [hya k]
    simp [ℓ, hρ]
  have h_step_55043 : ∀ k i, aux_sym_9536 (G (G g)) v (algebraMap E Ω (ℓ k i)) := fun k i => by
    simpa [ℓ, hρ] using (ha k i).2
  have h_step_53854 : ∀ p : MvPolynomial (Fin r) (gen c), aeval (R := E) y (MvPolynomial.map ρ p) = aeval y p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext hρ
  have h_step_13198 : ∀ (W : Polynomial (MvPolynomial (Fin r) (gen c))) (x : Ω),
      (W.map (MvPolynomial.map ρ)).eval₂ (aeval (R := E) y).toRingHom x = W.eval₂ (aeval y).toRingHom x := by
    intro W x
    rw [Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext h_step_53854
  have h_step_35702 : G g ≤ G (G g) := h_step_40784 aux_sym_8407
  have h_step_17904 : B.AuxStruct302 (G (G g)) y := ⟨by simp only [B]; omega, by simp; omega,
    fun k => mono (h_step_40784 aux_sym_8407) (h_step_19606.2.2 k)⟩
  have hint : ∀ i, ∃ W : Polynomial (MvPolynomial (Fin r) E), W.Monic ∧ W.natDegree ≤ auxDef_79 G g ∧
      W.eval₂ (aeval y).toRingHom (w i) = 0 := by
    intro i
    obtain ⟨W, h_step_52881, h_step_2235, -, h_step_30850⟩ := hInt B (G (G g)) Empty (Fin r) c y (w i) (h_step_2264 _ (aux_sym_8407.trans (h_step_40784 aux_sym_8407)))
      h_step_17904 (mono (aux_sym_8407.trans (h_step_40784 aux_sym_8407)) (hw i)) (h_step_48720 i)
    exact ⟨W.map (MvPolynomial.map ρ), h_step_52881.map _, Polynomial.natDegree_map_le.trans h_step_2235,
      (h_step_13198 W (w i)).trans h_step_30850⟩
  let u : (ι → ℕ) → Ω := fun t => ∑ i, (t i : Ω) * w i
  have h_step_13355 : ∀ t, IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (u t) := fun t =>
    IsIntegral.sum _ fun i _ => by rw [← nsmul_eq_mul]; exact (h_step_48720 i).nsmul _
  let : Algebra (MvPolynomial (Fin r) E) Ω := (aeval (R := E) y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) E) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 h_step_40408
  have : Module.IsTorsionFree (MvPolynomial (Fin r) E) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have h_step_15104 : ∀ t, IsIntegral (MvPolynomial (Fin r) E) (u t) := by
    intro t
    obtain ⟨p, hm, hp⟩ := h_step_13355 t
    refine ⟨(p.map h_step_34651.aevalEquiv.symm.toRingHom).map (MvPolynomial.map ρ), (hm.map _).map _, ?_⟩
    rw [show algebraMap (MvPolynomial (Fin r) E) Ω = (aeval (R := E) y).toRingHom from rfl, h_step_13198,
      Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (h_step_34651.aevalEquiv.apply_symm_apply s)
  let P : (ι → ℕ) → Polynomial (MvPolynomial (Fin r) E) := fun t => minpoly (MvPolynomial (Fin r) E) (u t)
  have hP : ∀ t, (P t).Monic ∧ (P t).eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 ∧
      ∀ Q : Polynomial (MvPolynomial (Fin r) E), Q.eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 →
        P t ∣ Q := fun t =>
    ⟨minpoly.monic (h_step_15104 t), by
      have := minpoly.aeval (MvPolynomial (Fin r) E) (u t)
      rw [Polynomial.aeval_def] at this
      exact this,
      fun Q hQ => minpoly.isIntegrallyClosed_dvd (h_step_15104 t) (by rw [Polynomial.aeval_def]; exact hQ)⟩
  have aux_sym_903 : ∀ t : ι → ℕ, (∀ i, t i ≤ aux_sym_389 G g) → (aux_sym_282 ℓ (P t) t).totalDegree ≤ 2 * auxDef_398 G g ∧
      ∀ β, aux_sym_6190 (auxDef_6457 G g) fun _ : Unit => (aux_sym_282 ℓ (P t) t).coeff β := by
    intro t ht
    have aux_sym_1236 : aux_sym_389 G g + 1 + Fintype.card ι ≤ aux_sym_389 G g * g + auxDef_79 G g := by
      have h1 : g < G g := by have := hG.2 g; nlinarith [Nat.lt_pow_self (show 1 < g + 2 by omega) (n := g + 2)]
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · subst h0
        have : aux_sym_389 G 0 = 1 := by simp [aux_sym_389]
        have h2 : G 0 < G (G 0) := by have := hG.2 (G 0); nlinarith [Nat.lt_pow_self (show 1 < G 0 + 2 by omega) (n := G 0 + 2)]
        omega
      · have : aux_sym_389 G g ≤ aux_sym_389 G g * g := Nat.le_mul_of_pos_right _ h0
        omega
    have hb : aux_sym_388 (aux_sym_389 G g + 1 + Fintype.card ι) (∑ i, C (t i : ℤ) * X i : MvPolynomial ι ℤ) := by
      have := AuxNs1070.sum_of_mvpoly_lem_2 (g := aux_sym_389 G g + 1) Finset.univ (fun i => (C (t i : ℤ) * X i : MvPolynomial ι ℤ))
        fun i _ => AuxNs1070.aux_lem_8754 (AuxNs3511.mvpoly_lem_66 _ (by
          simpa using (ht i).trans (Nat.lt_two_pow_self).le)) (AuxNs3511.mvpoly_lem_226 i)
      simpa using this
    have hq : AuxNs6360 (aux_sym_389 G g * g + auxDef_79 G g) w (u t) :=
      ⟨_, 1, AuxNs3511.aux_sym_6714 aux_sym_1236 hb, AuxNs3511.mvpoly_lem_66 1 (by simpa using Nat.one_le_two_pow), by simp, by simp [u]⟩
    have hu : aux_sym_9536 (auxDef_2130 G g) v (u t) := (h_step_50180 B _ ι).1 w (u t) (fun l => mono aux_sym_9087 (hw l)) hq
    have h_step_42115 : B.AuxStruct302 (auxDef_2130 G g) y := ⟨by simp only [B]; omega, by simp; omega,
      fun k => mono (by omega) (h_step_19606.2.2 k)⟩
    obtain ⟨Q, h_step_30683, h_step_17269, aux_sym_9943, h_step_17208⟩ := hInt B (auxDef_2130 G g) Empty (Fin r) c y (u t) (h_step_2264 _ (by omega)) h_step_42115 hu
      (h_step_13355 t)
    obtain ⟨h_step_28935, hPc, hPs⟩ := mvpoly_poly_le_of_card_lem h_step_4500 hG B (σ := Fin r) (m := aux_sym_6873 G g) (P := P t)
      (Q := Q.map (MvPolynomial.map ρ)) (hP t).1 (h_step_30683.map _) ((hP t).2.2 _ (by rw [h_step_13198]; exact h_step_17208))
      (by simp only [B]; omega) (by simp; omega) (Polynomial.natDegree_map_le.trans h_step_17269)
      (fun k => by rw [Polynomial.coeff_map]; exact (AuxNs1488.mvpoly_le_lem_341 _ _).trans (aux_sym_9943 k).1)
      (fun k α => by rw [Polynomial.coeff_map, MvPolynomial.coeff_map, hρ]; exact (aux_sym_9943 k).2 α)
    obtain ⟨aux_sym_8921, aux_sym_2965⟩ := mvpoly_alg_hom_le_of_poly_lem_2 h_step_50180 B ℓ (P t) t (m := auxDef_398 G g) (by omega) (by omega)
      (fun i => (ht i).trans h_step_40029) (by omega) (fun k => (hPc k).trans aux_sym_1136) (fun k i => mono h_step_54903 (h_step_55043 k i)) hPs
    exact ⟨aux_sym_8921, fun β => aux_lem_6255 aux_sym_6589 (aux_sym_2965 β)⟩
  have hD1 : 1 ≤ auxDef_79 G g := aux_sym_5404
  have h_step_31191 : auxDef_79 G g ^ Fintype.card ι ≤ aux_sym_389 G g := Nat.pow_le_pow_right hD1 hι
  let box : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (auxDef_79 G g ^ Fintype.card ι + 1)
  have h_step_9610 : ∀ t ∈ box, ∀ i, t i ≤ aux_sym_389 G g := fun t ht i =>
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i))).trans h_step_31191
  let d := 2 * auxDef_398 G g
  let aux_sym_450 : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (d + 1)
  let V : Finset E := insert 0 (box.biUnion fun t =>
    aux_sym_450.image fun e => (aux_sym_282 ℓ (P t) t).coeff (Finsupp.equivFunOnFinite.symm e))
  let s : Finset (MvPolynomial ι E) := box.image fun t => aux_sym_282 ℓ (P t) t
  have h_step_41258 : 1 ≤ G' g := by omega
  have h_step_27238 : box.card ≤ (aux_sym_389 G g + 1) ^ g := by
    simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have h_step_3622 : aux_sym_450.card ≤ (2 * auxDef_398 G g + 1) ^ g := by
    simp only [aux_sym_450, d, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_right (by omega) hι
  have h_step_10907 : 1 ≤ (2 * auxDef_398 G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨V, s, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
      Finset.card_image_le)) 1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul h_step_27238 h_step_3622) 1) aux_sym_6889
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact AuxNs1488.aux_lem_7501 ⟨X (), X_ne_zero _, AuxNs3511.mvpoly_lem_226 (), by simp⟩ h_step_41258
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      exact AuxNs1488.aux_lem_7501 ((aux_sym_903 t (h_step_9610 t ht)).2 _) aux_sym_3650
  · exact Finset.card_image_le.trans (h_step_27238.trans (le_trans (Nat.le_mul_of_pos_right _ h_step_10907) (by omega)))
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨(aux_sym_903 t (h_step_9610 t ht)).1.trans aux_sym_10300, fun α => ?_⟩
    by_cases hα : α ∈ (aux_sym_282 ℓ (P t) t).support
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨α, ?_, by simp⟩⟩)
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans (aux_sym_903 t (h_step_9610 t ht)).1)
    · rw [notMem_support_iff.1 hα]
      exact Finset.mem_insert_self _ _
  · intro L _ _ x
    constructor
    · intro hx
      refine of_mvpoly_poly_lem_84 hℓ hint P hP fun t ht => hx _ (Finset.mem_image_of_mem _ ?_)
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (ht i))
    · intro aux_sym_2720 q hq
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
      refine aux_sym_2720 _ ?_
      rw [aux_sym_8542]
      have e : (fun k => ∑ i, algebraMap E Ω (ℓ k i) * w i) = y := funext fun k => (hℓ k).symm
      rw [e]
      exact (hP t).2.1

end AuxNs3019.AuxNs3294
