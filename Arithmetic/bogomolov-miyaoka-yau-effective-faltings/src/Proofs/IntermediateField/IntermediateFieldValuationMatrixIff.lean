import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_7721

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
  {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}

theorem aux_iff_lem_289 (x : aux_sym_9762 Ω F) (β : S.aux_sym_10325) : M.Over x (S.aux_sym_2786 β) ↔ M.Over x β := by
  unfold AuxStruct121.Over
  rw [S.aux_sym_5386]
  exact or_comm

theorem aux_lem_29337 (β : S.aux_sym_10325) : M.AuxStruct4 (S.aux_sym_2786 β) = M.AuxStruct4 β := by
  ext a
  simp only [AuxStruct121.AuxStruct4, Set.mem_ofPred_eq, aux_iff_lem_289, S.aux_sym_5386]
  tauto

theorem aux_sym_7738 (k : AuxStruct41) (i : S.ι) : Nonempty (aux_sym_9762 L (S.K i)) := by
  have := k.aux_sym_5632.fld_2430 L (S.K i)
  infer_instance

theorem aux_eq_lem_5464 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1) (h2 : w a⁻¹ ≤ 1) :
    w a = 1 := by
  rw [map_inv₀] at h2
  have aux_sym_8036 : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ aux_sym_8036).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem aux_eq_zero_lem_1437 (k : AuxStruct41) {β : S.aux_sym_10325} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.AuxStruct4 β) (h2 : a⁻¹ ∈ M.AuxStruct4 β)
    (x : aux_sym_9762 Ω F) (hx : M.Over x β) : x.aux_sym_61 a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.aux_iff_lem_967 ha] at e1
  rw [x.aux_iff_lem_967 (inv_ne_zero ha), x.aux_eq_lem_15486 k.aux_sym_5632.aux_sym_7194 ha] at e2
  omega

theorem aux_ne_zero_lem_343 {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (β : S.aux_sym_10325) :
    G (S.aux_sym_2786 β) / G β ≠ 0 ∧ G (S.aux_sym_2786 β) / G β ∈ M.AuxStruct4 β ∧ (G (S.aux_sym_2786 β) / G β)⁻¹ ∈ M.AuxStruct4 β ∧
      G (S.aux_sym_2786 β) = G β * (G (S.aux_sym_2786 β) / G β) := by
  refine ⟨div_ne_zero (hG.ne _) (hG.ne _), hG.aux_sym_2786 β, ?_, (mul_div_cancel₀ _ (hG.ne β)).symm⟩
  have h := hG.aux_sym_2786 (S.aux_sym_2786 β)
  rw [S.aux_sym_5386, aux_lem_29337] at h
  rwa [inv_div]

theorem aux_eq_lem_507 (k : AuxStruct41) {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) {x : aux_sym_9762 Ω F} {β : S.aux_sym_10325}
    (hx : M.Over x β) : x.aux_sym_61 (G (M.sp x)) = x.aux_sym_61 (G β) := by
  rcases hx with h | h
  · rw [h]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := aux_ne_zero_lem_343 hG β
    rw [h, hu, k.aux_sym_5632.aux_sym_7194 Ω F x _ _ (hG.ne β) hu0,
      aux_eq_zero_lem_1437 k hu0 hu1 hu2 x (Or.inr h), add_zero]

theorem aux_eq_lem_12747 {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (x : aux_sym_9762 Ω F) :
    aux_sym_2075 M G x = -x.aux_sym_61 (G (M.sp x)) := by
  unfold aux_sym_2075
  rw [AuxNs84.aux_eq_lem_7444]
  exact hG.fin.subset fun y hy => by simpa using hy

theorem aux_eq_lem_648 {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (i : S.ι) (P : aux_sym_9762 L (S.K i)) :
    nnrealISupDef M G i = M.v i (G ⟨i, P⟩) := by
  have h : (fun P' => M.v i (G ⟨i, P'⟩)) = fun _ => M.v i (G ⟨i, P⟩) :=
    funext fun P' => hG.size i P' P
  have : Nonempty (aux_sym_9762 L (S.K i)) := ⟨P⟩
  show iSup _ = _
  rw [h, ciSup_const]

theorem aux_eq_lem_7425 {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (β : S.aux_sym_10325) : nnrealISupDef M G β.1 = M.v β.1 (G β) :=
  aux_eq_lem_648 hG β.1 β.2

theorem aux_eq_lem_6464 {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (β : S.aux_sym_10325) :
    nnrealISupDef M G (S.aux_sym_2786 β).1 = M.v (S.aux_sym_2786 β).1 (G β) := by
  obtain ⟨hu0, hu1, hu2, hu⟩ := aux_ne_zero_lem_343 hG β
  rw [aux_eq_lem_7425 hG (S.aux_sym_2786 β), hu, map_mul, aux_eq_lem_5464 hu0 hu1.2.2 hu2.2.2, mul_one]

theorem aux_ne_zero_lem_1062 (k : AuxStruct41) {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (i : S.ι) : nnrealISupDef M G i ≠ 0 := by
  obtain ⟨P⟩ := aux_sym_7738 k (S := S) i
  rw [aux_eq_lem_648 hG i P]
  exact (Valuation.ne_zero_iff _).mpr (hG.ne _)

theorem aux_lem_18539 (k : AuxStruct41) {t : Ω} (ht : AuxNs311 L t) {b : aux_sym_3292 L t} (hM : AuxNs4937 b.1 M)
    {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) {β : S.aux_sym_10325} (hβ : β ∉ S.aux_decl_114)
    (hs : ∀ x : aux_sym_9762 Ω F, x.aux_sym_61 (G (M.sp x)) ≠ 0 → M.sp x ≠ β) : M.aux_sym_120 Ω β (G β) = 0 := by
  have h := k.AuxNs336 ht hM β (hG.ne β)
  rw [if_neg hβ, add_zero] at h
  rw [← h]
  have h_step_19063 : S.aux_sym_2786 β = β := by
    by_contra aux_sym_8036
    exact hβ (by simp [AuxNs5357.aux_decl_114, aux_sym_8036])
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [finsum_eq_if]
  split_ifs with hx
  swap
  · rfl
  have hx' : M.sp x = β := by
    rcases hx with h' | h'
    · exact h'
    · rwa [h_step_19063] at h'
  by_contra aux_sym_8036
  exact hs x (by rwa [hx']) hx'

theorem aux_mem_lem_845 {T : Set S.aux_sym_10325} (hT : T.Finite) (i : S.ι) :
    {P : aux_sym_9762 L (S.K i) | (⟨i, P⟩ : S.aux_sym_10325) ∈ T}.Finite :=
  Set.Finite.of_finite_image (f := fun P => (⟨i, P⟩ : S.aux_sym_10325))
    (hT.subset (by rintro _ ⟨P, hP, rfl⟩; exact hP)) (fun P _ Q _ h => by simpa using h)

theorem aux_eq_lem_1028 (k : AuxStruct41) {t : Ω} (ht : AuxNs311 L t) {b : aux_sym_3292 L t} (hM : AuxNs4937 b.1 M)
    {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (i : S.ι) (P : aux_sym_9762 L (S.K i)) :
    auxDef_3210 M G i P = -M.aux_sym_120 Ω ⟨i, P⟩ (G ⟨i, P⟩) := by
  unfold auxDef_3210
  rw [AuxNs84.aux_eq_lem_7444]
  refine ((aux_mem_lem_845 S.aux_decl_114.finite_toSet i).union (aux_mem_lem_845 (hG.fin.image M.sp) i)).subset
    fun Q hQ => ?_
  simp only [Function.mem_support, ne_eq, neg_eq_zero] at hQ
  by_contra hno
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq,
    not_or, not_exists, not_and] at hno
  exact hQ (aux_lem_18539 k ht hM hG hno.1 fun x hx aux_sym_2720 => hno.2 x hx aux_sym_2720)

theorem aux_eq_lem_5328 (k : AuxStruct41) {t : Ω} (ht : AuxNs311 L t) {b : aux_sym_3292 L t} (hM : AuxNs4937 b.1 M)
    {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (β : S.aux_sym_10325) : auxDef_3210 M G β.1 β.2 = -M.aux_sym_120 Ω β (G β) :=
  aux_eq_lem_1028 k ht hM hG β.1 β.2

theorem aux_lem_10484 (k : AuxStruct41) {t : Ω} (ht : AuxNs311 L t) {b : aux_sym_3292 L t} (X : Frame Ω F)
    (hM : AuxNs4937 b.1 M) (hR : AuxNs934) {γ : S.aux_sym_10325} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.AuxStruct4 γ)
    (h2 : a⁻¹ ∈ M.AuxStruct4 γ) : M.aux_sym_120 Ω γ a = 0 := by
  have hV := k.aux_decl_222 ht hM
  have aux_sym_6589 : M.v γ.1 a = 1 := aux_eq_lem_5464 ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have h_step_23599 : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.aux_sym_2057 γ.1 a h1.2.1).mp h0
    rw [aux_sym_6589] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a aux_sym_6589] at g2
  rw [hV.aux_sym_7887 γ a 1 (by rw [one_smul]; exact aux_sym_6589), one_smul]
  rw [γ.2.aux_iff_lem_967 h_step_23599] at g1
  rw [γ.2.aux_iff_lem_967 (inv_ne_zero h_step_23599), γ.2.aux_eq_lem_15486 k.aux_sym_5632.aux_sym_7194 h_step_23599] at g2
  omega

theorem aux_iff_lem_813 (k : AuxStruct41) {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (φ : F) :
    φ ∈ auxDef_3305 M G ↔ φ ∈ aux_sym_2217 Ω (aux_sym_2075 M G) ∧ aux_sym_10002 M G φ ≤ 1 := by
  have hn : aux_sym_10002 M G φ ≤ 1 ↔ ∀ i, M.v i φ ≤ nnrealISupDef M G i := by
    unfold aux_sym_10002
    rw [Finset.sup_le_iff]
    simp only [Finset.mem_univ, true_imp_iff]
    exact forall_congr' fun i => div_le_one₀ (pos_iff_ne_zero.mpr (aux_ne_zero_lem_1062 k hG i))
  have hq : ∀ (i : S.ι) (g : F), g ≠ 0 → (M.v i (φ / g) ≤ 1 ↔ M.v i φ ≤ M.v i g) :=
    fun i g hg => by
      rw [map_div₀]
      exact div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hg))
  have ho : ∀ (x : aux_sym_9762 Ω F) (g : F), g ≠ 0 → (x.aux_decl_218 0 (φ / g) ↔ x.aux_decl_218 (x.aux_sym_61 g) φ) :=
    fun x g hg => by
      by_cases h0 : φ = 0
      · subst h0
        simp [aux_sym_9762.aux_decl_218]
      · rw [x.aux_iff_lem_967 (div_ne_zero h0 hg), x.aux_iff_lem_967 h0, x.aux_eq_lem_10546 k.aux_sym_5632.aux_sym_7194 h0 hg]
        omega
  rw [k.aux_sym_5632.aux_sym_3971 Ω F, hn]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun i => ?_⟩
    · rw [aux_eq_lem_12747 hG, neg_neg]
      exact (ho x _ (hG.ne _)).mp ((h (M.sp x)).1 x (Or.inl rfl))
    · obtain ⟨P⟩ := aux_sym_7738 k (S := S) i
      rw [aux_eq_lem_648 hG i P]
      exact (hq i _ (hG.ne _)).mp (h ⟨i, P⟩).2.1
  · rintro ⟨h1, h2⟩ β
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · have h3 := h1 x
      rw [aux_eq_lem_12747 hG, neg_neg, aux_eq_lem_507 k hG hx] at h3
      exact (ho x _ (hG.ne _)).mpr h3
    · exact (hq _ _ (hG.ne _)).mpr (aux_eq_lem_7425 hG β ▸ h2 β.1)
    · exact (hq _ _ (hG.ne _)).mpr (aux_eq_lem_6464 hG β ▸ h2 (S.aux_sym_2786 β).1)

theorem aux_sym_5846 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} (k : AuxStruct41) (hMod : AuxNs6188 X b M)
    {G : S.aux_sym_10325 → F} (hG : AuxStruct59 M G) (W : Submodule Ω F) (hW : Module.Finite Ω W) :
    AuxNs420 b (aux_sym_10002 M G) W := by
  have hc : ∀ i, ∃ c : Ω, nnrealISupDef M G i = b c := fun i => by
    obtain ⟨P⟩ := aux_sym_7738 k (S := S) i
    rw [aux_eq_lem_648 hG i P]
    exact hMod.group i _
  choose c hc using hc
  have hc0 : ∀ i, c i ≠ 0 := fun i h => aux_ne_zero_lem_1062 k hG i (by rw [hc i, h, map_zero])
  let s : S.ι → F := fun i => algebraMap Ω F (c i)⁻¹
  have hs : s ≠ 0 := fun h => by
    have h3 := congrFun h S.pos.some
    simp [s, hc0] at h3
  convert hMod.dim s W hs hW using 1
  funext q
  unfold aux_sym_10002
  congr 1
  funext i
  simp only [s, map_mul, hMod.ext, map_inv₀, hc i, div_eq_mul_inv]

end aux_sym_7721

theorem aux_sym_7721 : auxDef_14212 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  have hV := k.aux_decl_222 ht hM
  refine ⟨fun x β hx => ?_, fun β => ?_, fun i => aux_sym_7721.aux_ne_zero_lem_1062 k hG i,
    fun φ => aux_sym_7721.aux_iff_lem_813 k hG φ, fun c φ => ?_,
    fun W hW => aux_sym_7721.aux_sym_5846 k (k.aux_sym_21 ht X hM) hG W hW⟩
  · rw [aux_sym_7721.aux_eq_lem_12747 hG, aux_sym_7721.aux_eq_lem_507 k hG hx]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := aux_sym_7721.aux_ne_zero_lem_343 hG β
    refine ⟨aux_sym_7721.aux_eq_lem_5328 k ht hM hG β, ?_, aux_sym_7721.aux_eq_lem_7425 hG β, aux_sym_7721.aux_eq_lem_6464 hG β⟩
    have h_step_46587 : G (S.aux_sym_2786 β) / G β ∈ M.AuxStruct4 (S.aux_sym_2786 β) := by rw [aux_sym_7721.aux_lem_29337]; exact hu1
    have h_step_26506 : (G (S.aux_sym_2786 β) / G β)⁻¹ ∈ M.AuxStruct4 (S.aux_sym_2786 β) := by rw [aux_sym_7721.aux_lem_29337]; exact hu2
    rw [aux_sym_7721.aux_eq_lem_5328 k ht hM hG (S.aux_sym_2786 β), hu, hV.aux_sym_7718 _ _ _ (hG.ne β) hu0,
      aux_sym_7721.aux_lem_10484 k ht X hM hR hu0 h_step_46587 h_step_26506, add_zero]
  · unfold aux_sym_10002
    rw [NNReal.mul_finset_sup]
    congr 1
    funext i
    rw [hV.smul, mul_div_assoc]

end aux_sym_5167.AuxNs6225.AuxNs36
