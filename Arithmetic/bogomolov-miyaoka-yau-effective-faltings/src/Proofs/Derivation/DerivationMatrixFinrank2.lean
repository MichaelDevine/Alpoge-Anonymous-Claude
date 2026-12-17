import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxStruct10

open Module aux_sym_5167.AuxNs6291
open scoped Classical Matrix


variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

theorem aux_lem_8885 (hC : AuxNs2638) (f : F) : {P : aux_sym_9762 Ω F | ¬P.aux_decl_218 0 f}.Finite := by
  by_cases hf : f = 0
  · simp [hf, aux_sym_9762.aux_decl_218]
  · exact (hC.fld_2726 Ω F f hf).subset fun P hP h0 => hP (Or.inr h0.ge)

omit [AuxNs699 Ω F] in
theorem alg_hom_ne_lem_8 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem aux_eq_zero_lem_1135 (hC : AuxNs2638) (P : aux_sym_9762 Ω F) {z : F} (hz : P.aux_sym_61 z = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.aux_decl_4 z i 1 = 0 := by
  have h := (hC.fld_1145 Ω F P z 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) hz
    (P.aux_sym_10205 0) (by omega) ?_).2 i (by simp; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite, ite_mul]
    omega

theorem alg_hom_eq_lem_63 (hC : AuxNs2638) (X : Frame Ω F) (P : aux_sym_9762 Ω F) (hx : P.aux_decl_218 0 X.x) (hK : X.K P = 0) :
    P.aux_sym_61 (X.x - algebraMap Ω F (P.val X.x)) = 1 := by
  set z' := X.x - algebraMap Ω F (P.val X.x) with hz'
  have h_step_18726 : z' ≠ 0 := sub_ne_zero.2 (alg_hom_ne_lem_8 X _)
  have h1 : 1 ≤ P.aux_sym_61 z' := (P.alg_hom_lem_99 hC hx).resolve_left h_step_18726
  by_contra aux_sym_8036
  have hz : P.aux_sym_61 P.aux_sym_350 = 1 := P.aux_eq_lem_12895 hC.fld_1474
  obtain ⟨h_step_48117, h_step_47719⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
  have hDz : P.aux_sym_61 (X.D P.aux_sym_350) = 0 := by omega
  obtain ⟨-, aux_sym_4200⟩ := hC.fld_264 Ω F P P.aux_sym_350 (X.D.restrictScalars ℤ) 0 hz (fun c => by simp)
  have e := aux_sym_4200 z' (P.aux_sym_61 z' - 1)
  have hD1 : (X.D.restrictScalars ℤ) z' = 1 := by simp [z', X.hD]
  rw [hD1, aux_eq_zero_lem_1135 hC P hz (by omega)] at e
  simp only [Derivation.coe_restrictScalars, hDz, Derivation.zero_apply, zero_add] at e
  have hI : Finset.Icc (0 : ℤ) (P.aux_sym_61 z' - 1 + 1 - P.aux_sym_61 z') = {0} := by
    rw [show P.aux_sym_61 z' - 1 + 1 - P.aux_sym_61 z' = 0 by ring]
    rfl
  rw [hI, Finset.sum_singleton] at e
  have c1 := (hC.fld_1823 Ω F P P.aux_sym_350 (X.D P.aux_sym_350) hz h_step_48117).2
  have c2 := (hC.fld_1823 Ω F P P.aux_sym_350 z' hz h_step_18726).2
  rw [hDz] at c1
  have aux_sym_10146 : ((P.aux_sym_61 z' - 1 - 0 + 1 : ℤ) : Ω) ≠ 0 := by
    have := AuxNs699.fld_2218 (k := Ω) (F := F)
    rw [show P.aux_sym_61 z' - 1 - 0 + 1 = P.aux_sym_61 z' by ring]
    exact_mod_cast (show P.aux_sym_61 z' ≠ 0 by omega)
  rw [show P.aux_sym_61 z' - 1 - 0 + 1 = P.aux_sym_61 z' by ring] at e aux_sym_10146
  exact mul_ne_zero (mul_ne_zero c1 aux_sym_10146) c2 e.symm

theorem aux_lem_32931 (hC : AuxNs2638) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : AuxNs1031 d a) : ∃ B : Finset (aux_sym_9762 Ω F), ∀ P, P ∉ B → P.aux_decl_218 0 (a P.aux_sym_350) := by
  refine ⟨(aux_lem_8885 hC X.x).toFinset ∪ (aux_lem_8885 hC (a X.x)).toFinset ∪ X.K.support, fun P hP => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or,
    not_not] at hP
  obtain ⟨⟨hx, hax⟩, hK⟩ := hP
  have hz := alg_hom_eq_lem_63 hC X P hx hK
  obtain ⟨h_step_1592, -⟩ := hC.fld_264 Ω F P _ a d hz ha
  have hmem : a (X.x - algebraMap Ω F (P.val X.x)) ∈ P.R := by
    rw [map_sub, ha, hC.aux_sym_1768]
    exact P.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 hax (P.aux_sym_1816 hC.fld_124 _)
  have aux_sym_5649 : P.aux_sym_350 ∈ P.R :=
    (hC.aux_sym_1768 Ω F P _).2 (Or.inr (by rw [P.aux_eq_lem_12895 hC.fld_1474]; omega))
  exact (hC.aux_sym_1768 Ω F P _).1 (h_step_1592.2 hmem _ aux_sym_5649)


def linearMapRingHomDef_5 (hC : AuxNs2638) (X : Frame Ω F) (P : aux_sym_9762 Ω F) : F →ₗ[Ω] Ω where
  toFun := X.aux_sym_81 P
  map_add' f g := (hC.fld_2548 Ω F X P f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, (hC.fld_2548 Ω F X P f 0 c).2, smul_eq_mul, RingHom.id_apply]

theorem aux_eq_lem_15294 (hC : AuxNs2638) (X : Frame Ω F) (P : aux_sym_9762 Ω F) (f : F) : linearMapRingHomDef_5 hC X P f = X.aux_sym_81 P f :=
  rfl

def aux_sym_352 (hC : AuxNs2638) (X : Frame Ω F) (S : Finset (aux_sym_9762 Ω F)) : F →ₗ[Ω] Dual Ω (X.R 2 0) :=
  LinearMap.mk₂ Ω (fun h (q : X.R 2 0) => ∑ P ∈ S, linearMapRingHomDef_5 hC X P (h * q))
    (fun h h' q => by simp [add_mul, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])
    (fun h q q' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])

theorem aux_eq_lem_1670 (hC : AuxNs2638) (X : Frame Ω F) (S : Finset (aux_sym_9762 Ω F)) (h : F) (q : X.R 2 0) :
    aux_sym_352 hC X S h q = ∑ P ∈ S, X.aux_sym_81 P (h * q) :=
  rfl

theorem aux_lem_1257 (hC : AuxNs2638) (X : Frame Ω F) (P : aux_sym_9762 Ω F) {u : F} (hu : P.aux_decl_218 0 u) :
    P.aux_decl_218 (X.K P) (u / X.D P.aux_sym_350) := by
  obtain ⟨hD0, hK⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P (P.aux_eq_lem_12895 hC.fld_1474)
  have hi : P.aux_decl_218 (X.K P) (X.D P.aux_sym_350)⁻¹ := Or.inr (by rw [P.aux_eq_lem_15486 hC.aux_sym_7194 hD0]; omega)
  simpa [div_eq_mul_inv] using P.aux_sym_1014 hC.aux_sym_7194 hu hi

theorem sum_ne_zero_of_finset_lem_4 (hC : AuxNs2638) (X : Frame Ω F) (S : Finset (aux_sym_9762 Ω F)) {P : aux_sym_9762 Ω F} (hP : P ∈ S)
    {q : F} (hq : q ≠ 0) : ∃ h, ∑ Q ∈ S, X.aux_sym_81 Q (h * q) ≠ 0 := by
  have hM := hC.aux_sym_7194
  set z := P.aux_sym_350
  have hz : P.aux_sym_61 z = 1 := P.aux_eq_lem_12895 hC.fld_1474
  have h_step_18726 : z ≠ 0 := P.aux_ne_zero_lem_266 hC.fld_1474
  obtain ⟨hD0, hK⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
  set m : ℤ := -X.K P - 1 - P.aux_sym_61 q
  obtain ⟨h, hh⟩ := hC.fld_520 Ω F S (fun Q => if Q = P then z ^ m else 0)
    (fun Q => if Q = P then m + 1 else -X.K Q - Q.aux_sym_61 q)
  refine ⟨h, ?_⟩
  have h_step_15193 : z ^ m ≠ 0 := zpow_ne_zero _ h_step_18726
  have h_step_9658 : P.aux_sym_61 (z ^ m) = m := by rw [P.aux_eq_lem_11419 hM h_step_18726, hz, mul_one]
  have h_step_150 : P.aux_sym_61 h = m := by
    have e := hh P hP
    simp only [ite_true] at e
    have hsum : z ^ m + (h - z ^ m) = h := by ring
    rcases e with e | e
    · rw [sub_eq_zero] at e
      rw [e, h_step_9658]
    · rw [← hsum, P.aux_lem_25731 hC h_step_15193 (by omega), h_step_9658]
  have aux_sym_8602 : h ≠ 0 := by
    intro e
    rw [e, aux_sym_9762.aux_sym_210] at h_step_150
    rcases hh P hP with e' | e'
    · simp only [ite_true, e, zero_sub, neg_eq_zero] at e'
      exact h_step_15193 e'
    · simp only [ite_true, e, zero_sub, P.aux_sym_285 hM, h_step_9658] at e'
      omega
  rw [Finset.sum_eq_single P]
  · have hg : P.aux_decl_218 (-X.K P - 1) (h * q) := Or.inr (by rw [hM Ω F P h q aux_sym_8602 hq, h_step_150]; omega)
    rw [hC.fld_1124 Ω F X P z (h * q) hz hg]
    have aux_sym_8036 : h * q * z / X.D z ≠ 0 := by
      simp [aux_sym_8602, hq, h_step_18726, hD0]
    have h_step_26621 : P.aux_sym_61 (h * q * z / X.D z) = 0 := by
      rw [P.aux_eq_lem_10546 hM (by simp [aux_sym_8602, hq, h_step_18726]) hD0, hM Ω F P _ _ (mul_ne_zero aux_sym_8602 hq) h_step_18726,
        hM Ω F P h q aux_sym_8602 hq, h_step_150, hz]
      omega
    exact (P.aux_iff_lem_31 hC aux_sym_8036 (Or.inr h_step_26621.ge)).2 h_step_26621
  · intro Q hQ hQP
    apply hC.fld_2770 Ω F X Q
    have e := hh Q hQ
    simp only [hQP, ite_false, sub_zero] at e
    have := Q.aux_sym_1014 hM e (Or.inr le_rfl : Q.aux_decl_218 (Q.aux_sym_61 q) q)
    exact Q.aux_lem_27824 (le_of_eq (by ring)) this
  · intro h'
    exact absurd hP h'

theorem aux_lem_5852 (hC : AuxNs2638) (X : Frame Ω F) [FiniteDimensional Ω (X.R 2 0)] (S : Finset (aux_sym_9762 Ω F))
    {P : aux_sym_9762 Ω F} (hP : P ∈ S) : LinearMap.range (aux_sym_352 hC X S) = ⊤ := by
  have hW : (LinearMap.range (aux_sym_352 hC X S)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    rw [Submodule.mem_bot]
    by_contra h0
    obtain ⟨h, hh⟩ := sum_ne_zero_of_finset_lem_4 hC X S hP (q := (q : F)) (by simpa using h0)
    exact hh (hq _ ⟨h, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (aux_sym_352 hC X S)), hW,
    Submodule.dualAnnihilator_bot]

end aux_sym_5167.AuxNs6225.AuxNs18.AuxStruct10

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module aux_sym_5167.AuxNs6291 AuxStruct10
open scoped Classical Matrix

theorem aux_sym_3245 : auxDef_10459 := by
  intro k aux_sym_3262 L Ω F _ _ _ _ _ _ t hB hg C r ξ d a aux_sym_1538 h_step_40507 hlift aux_sym_1427
  have hC : AuxNs2638 := k.aux_sym_5632
  have hM := hC.aux_sym_7194
  set X := C.X with hX
  have : FiniteDimensional Ω (X.R 2 0) := hC.fld_1753 Ω F _
  set bas := Module.finBasis Ω (X.R 2 0)
  set η : Fin (finrank Ω (X.R 2 0)) → F := fun j => (bas j : F) with hη
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F X
  set κ : Fin (finrank Ω (X.R 2 0)) → Ω := fun j => aux_sym_1211 X a (η j) with hκ
  have h_step_17674 : ∀ j, κ j = θ d (bas j) := fun j => hθ d a hlift (bas j)
  set S := (aux_lem_8885 (Ω := Ω) hC X.x).toFinset with h_step_38171
  have hS : ∀ P : aux_sym_9762 Ω F, P ∈ S ↔ X.x ∉ P.R := fun P => by
    rw [h_step_38171, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hC.aux_sym_1768]
  obtain ⟨P₀, hP₀⟩ : ∃ P, P ∈ S := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := hC.fld_1799 Ω F X.x fun P => by
      have := h P
      rwa [hS, not_not, hC.aux_sym_1768] at this
    exact alg_hom_ne_lem_8 X c hc
  have h_step_40667 : ∀ i, ∃ h, aux_sym_352 hC X S h = bas.coord i := fun i => by
    have : bas.coord i ∈ LinearMap.range (aux_sym_352 hC X S) := by
      rw [aux_lem_5852 hC X S hP₀]
      exact Submodule.mem_top
    exact this
  choose h hh using h_step_40667
  obtain ⟨B, h_step_23733⟩ := aux_lem_32931 hC X hlift
  set T := S ∪ B with hT
  set h_step_8524 : ValuationSubring F → Fin (finrank Ω (X.R 2 0)) → F := fun V j => if X.x ∈ V then 0 else h j
    with h_step_34471
  set g : aux_sym_9762 Ω F → F := fun P => a P.aux_sym_350 / X.D P.aux_sym_350 - ∑ j, κ j • h_step_8524 P.R j with hg'
  have aux_sym_6647 : ∀ P j, P ∉ S → h_step_8524 P.R j = 0 := fun P j hP => by
    rw [hS, not_not] at hP
    simp [h_step_8524, hP]
  have hon : ∀ P j, P ∈ S → h_step_8524 P.R j = h j := fun P j hP => by
    rw [hS] at hP
    simp [h_step_8524, hP]
  have h_step_35907 : ∀ q ∈ X.R 1 (-(-X.K)), ∑ P ∈ T, X.aux_sym_81 P (g P * q) = 0 := by
    intro q hq
    have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
      simp only [Frame.R]
      congr 1
      abel
    rw [hR] at hq
    set q' : X.R 2 0 := ⟨q, hq⟩
    have h_step_52776 : ∀ P : aux_sym_9762 Ω F, P.aux_decl_218 (-(2 * X.K P)) q := fun P => by
      have := (hC.aux_sym_3971 Ω F _ q).1 hq P
      simpa using this
    have hsplit : ∀ P, X.aux_sym_81 P (g P * q) = X.aux_sym_81 P (q * a P.aux_sym_350 / X.D P.aux_sym_350) -
        ∑ j, κ j * X.aux_sym_81 P (h_step_8524 P.R j * q) := fun P => by
      rw [← aux_eq_lem_15294 hC, ← aux_eq_lem_15294 hC]
      have : g P * q = q * a P.aux_sym_350 / X.D P.aux_sym_350 - ∑ j, κ j • (h_step_8524 P.R j * q) := by
        simp only [g, sub_mul, Finset.sum_mul, smul_mul_assoc]
        ring
      rw [this, map_sub, map_sum]
      simp [aux_eq_lem_15294]
    simp only [hsplit, Finset.sum_sub_distrib]
    have hA : ∑ P ∈ T, X.aux_sym_81 P (q * a P.aux_sym_350 / X.D P.aux_sym_350) = aux_sym_1211 X a q := by
      rw [aux_sym_1211, finsum_eq_sum_of_support_subset _ (s := T)]
      intro P hP
      by_contra h_step_44540
      apply hP
      apply hC.fld_2770 Ω F X P
      have h1 := P.aux_sym_1014 hM (h_step_52776 P) (aux_lem_1257 hC X P (h_step_23733 P fun hb => h_step_44540 (Finset.mem_union_right _ hb)))
      rw [mul_div_assoc]
      exact P.aux_lem_27824 (le_of_eq (by ring)) h1
    have hB' : ∑ P ∈ T, ∑ j, κ j * X.aux_sym_81 P (h_step_8524 P.R j * q) = ∑ j, κ j * bas.repr q' j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := B)) fun P _ hP => by
        rw [aux_sym_6647 P j hP, zero_mul, ← aux_eq_lem_15294 hC, map_zero]]
      rw [Finset.sum_congr rfl fun P hP => by rw [hon P j hP]]
      rw [← Module.Basis.coord_apply, ← hh j, aux_eq_lem_1670]
    rw [hA, hB', show (q : F) = (q' : F) from rfl, hθ d a hlift q']
    have e1 : θ d q' = ∑ j, bas.repr q' j * κ j := by
      conv_lhs => rw [← bas.sum_repr q']
      simp only [map_sum, map_smul, smul_eq_mul, ← h_step_17674]
    rw [e1, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨f, h_step_48527, h_step_46267⟩ := (hC.aux_sym_982 Ω F X (-X.K) T g).2 h_step_35907
  set a' : Derivation ℤ F F := a - f • X.D.restrictScalars ℤ with ha'
  have hlift' : AuxNs1031 d a' := fun c => by simp [a', hlift c]
  have hκ' : ∀ q : X.R 2 0, aux_sym_1211 X a' q = aux_sym_1211 X a q := fun q => by rw [hθ d a' hlift', hθ d a hlift]
  obtain ⟨k₀, hk₀⟩ := aux_sym_3262.fld_2839 L Ω t hB F (C.ν 3) (C.X.R 3 0) (k.aux_sym_6983 L Ω F t hB hg C 3 (by norm_num)).1
  obtain ⟨A, hA⟩ := hk₀ k₀ le_rfl
  refine ⟨finrank Ω (X.R 2 0), ⟨X, a', h, κ, fun i j => ξ i (η j), A, k₀⟩, η, rfl,
    ⟨?_, ?_, ?_, ⟨d, aux_sym_1538, h_step_40507, hlift'⟩, fun j => (hκ' (bas j)).symm, ?_, fun _ _ => rfl, hA⟩, ?_⟩
  ·
    have : Set.range η = (X.R 2 0).subtype '' Set.range bas := Set.range_comp _ _
    rw [this, Submodule.span_image, bas.span_eq, Submodule.map_top, Submodule.range_subtype]
  · exact bas.linearIndependent.map' (X.R 2 0).subtype (Submodule.ker_subtype _)
  ·
    intro i j
    show ∑ᶠ y : aux_sym_9762 Ω F, X.aux_sym_81 y (h_step_8524 y.R i * η j) = _
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Finset.sum_congr rfl fun P hP => by rw [hon P i hP], ← aux_eq_lem_1670 hC X S (h i) (bas j), hh i,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    · intro P hP
      by_contra h_step_32314
      apply hP
      simp [aux_sym_6647 P i h_step_32314, ← aux_eq_lem_15294 hC]
  ·
    intro y
    obtain ⟨hD0, -⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 y (y.aux_eq_lem_12895 hC.fld_1474)
    have he : a' y.aux_sym_350 / X.D y.aux_sym_350 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j) = g y - f := by
      simp only [a', g, h_step_8524, Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply,
        Derivation.coe_restrictScalars, smul_eq_mul]
      field_simp
      ring
    show y.aux_decl_218 (X.K y) (a' y.aux_sym_350 / X.D y.aux_sym_350 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j))
    rw [he]
    by_cases hy : y ∈ T
    · have := y.aux_sym_7075 hM (h_step_48527 y hy)
      simpa using this
    · have hyS : y ∉ S := fun h' => hy (Finset.mem_union_left _ h')
      have h_step_17361 : y ∉ B := fun h' => hy (Finset.mem_union_right _ h')
      have hgy : g y = a y.aux_sym_350 / X.D y.aux_sym_350 := by simp [g, aux_sym_6647 y _ hyS]
      have hf := h_step_46267 y hy
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hf
      rw [hgy]
      exact y.aux_sym_3675 hM hC.aux_sym_3120 (aux_lem_1257 hC X y (h_step_23733 y h_step_17361)) hf
  ·
    intro v aux_sym_6589
    set q' : X.R 2 0 := ∑ j, v j • bas j
    have hξ : ∀ i, ξ i (q' : F) = 0 := fun i => by
      have e := congrFun aux_sym_6589 i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
      rw [← e]
      simp only [q', Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, η]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e := aux_sym_1427 (q' : F) q'.2 hξ
    rw [hθ d a hlift q'] at e
    simp only [q', map_sum, map_smul, smul_eq_mul, ← h_step_17674] at e
    show ∑ j, κ j * v j = 0
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end aux_sym_5167.AuxNs6225.AuxNs18
