import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.NumberField.NumberFieldMvpolyAlgHomEqZero
import Proofs.NumberField.NumberFieldPlaceValuationEq2
import Proofs.IntermediateField.IntermediateFieldCard

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module Height

namespace aux_sym_5167.AuxNs5216.AuxNs2168

theorem aux_ne_zero_lem_623 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : AuxNs400 k K} {Δ : AuxNs4000 Y} {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (h : Δ.algHomDef_213 m τ f) : f 0 ≠ 0 := by
  intro h0
  exact h.2.1.1 (by simp [aux_decl_196, h0])

theorem log_le_lem_384 (E : Type) [Field E] [NumberField E] : 0 ≤ Real.log |(discr E : ℝ)| := by
  apply Real.log_nonneg
  have := discr_ne_zero E
  exact_mod_cast Int.one_le_abs this

end aux_sym_5167.AuxNs5216.AuxNs2168

namespace aux_sym_5167.AuxNs5216

open AuxNs2168 AuxNs5170

theorem aux_lem_20091 : auxDef_1675 := by
  intro aux_sym_734 h_step_21953 alg rel aux_sym_4789 k K _ _ _ _ Y Δ p m e τ f q c hk h_step_23817 hc hq
  classical
  have aux_sym_706 : f 0 ≠ 0 := aux_ne_zero_lem_623 h_step_23817
  obtain ⟨r, t, ht⟩ := exists_of_intermediate_field_lem_7 hk
  obtain ⟨AuxStruct114, aux_sym_4746, h_step_41509, hrel⟩ := rel k K Y Δ p m r τ f t hk ht h_step_23817
  let h_step_41757 : Finset K := AuxStruct114 ∪ AuxStruct114.image (·⁻¹) ∪ aux_sym_4746 ∪ Finset.univ.image (fun i => (Y.x i)⁻¹)
  obtain ⟨aux_sym_10825, g1, aux_sym_4939, h_step_49740, aux_sym_2202⟩ := h_step_21953 k K Y h_step_41757
  refine ⟨aux_sym_10825 * q 0, g1 + e, aux_sym_4939.mul (hq 0).1, ?_, ?_⟩
  · rw [map_mul, (hq 0).2]
    exact mul_ne_zero h_step_49740 (mul_ne_zero hc aux_sym_706)
  intro F _ _ T hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have h_step_7463 := intermediate_field_lem_9 hk hF
  obtain ⟨r', t', ht'⟩ := exists_of_intermediate_field_lem_7 h_step_7463
  obtain ⟨h, aux_sym_8497, aux_sym_8602, hA⟩ := alg F (Fin r') t' (T ∪ Finset.univ.image (fun i => algebraMap k F (t i)))
    (fun a _ => aux_lem_146 ht' a)
  choose aux_sym_2857 h_step_2826 using hrel
  let B : ℕ → ℝ := fun d => max aux_sym_8497 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (aux_sym_2857 d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ aux_sym_4746} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := aux_sym_4789 F ι r' t' C h_step_7463 ht'
  have h_step_45996 : ∀ i : Fin p, f i.succ / f 0 ∈ aux_sym_4746 := fun i => h_step_41509 i.succ
  refine (hfin.image (fun σ i => σ (Sum.inl ⟨f i.succ / f 0, h_step_45996 i⟩))).subset ?_
  rintro v ⟨y, hyp, h_step_17485, h_step_49637, aux_sym_6589⟩
  rw [map_mul] at h_step_17485
  have h_step_24547 : aeval y aux_sym_10825 ≠ 0 := left_ne_zero_of_mul h_step_17485
  have h_step_13507 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul h_step_17485
  obtain ⟨s, h_step_53037, hsk, hsx⟩ := aux_sym_2202 F y hyp h_step_24547
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply hyp.1
    funext i
    rw [(hsx i).2, h0, zero_mul, Pi.zero_apply]
  have h_step_44704 : ∀ a ∈ AuxStruct114, a ∈ s.A ∧ a⁻¹ ∈ s.A := fun a ha =>
    ⟨h_step_53037 a (by simp [h_step_41757, ha]), h_step_53037 _ (by
      simp only [h_step_41757, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))⟩
  have h_step_14394 : ∀ a ∈ aux_sym_4746, a ∈ s.A := fun a ha => h_step_53037 a (by simp [h_step_41757, ha])
  have h_step_48036 : ∀ i, (Y.x i)⁻¹ ∈ s.A := fun i => h_step_53037 _ (by simp [h_step_41757])
  have h_step_31961 : ∀ j, aeval y (q j) = y 0 ^ e * s.val (c * f j) := fun j => by
    rw [← (hq j).2]
    exact (aeval_eq_of_mvpoly_alg_hom_lem_14 s hsk Y.x y hsx (hq j).1).2
  have h_step_37704 : ∀ j, c * f j ∈ s.A := fun j => by
    rw [← (hq j).2]
    exact (aeval_eq_of_mvpoly_alg_hom_lem_14 s hsk Y.x y hsx (hq j).1).1
  let σ : ι → F := fun
    | Sum.inl a => s.val a.1
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => algebraMap k F (t i)
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro E _ _ π hπ h_step_45483 h_step_11632 i
    have hL := log_le_lem_384 E
    set L := Real.log |(discr E : ℝ)|
    set d := finrank ℚ E
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := h_step_11632 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ aux_sym_8497 * (d + H) → X ≤ B d * (1 + L + H) := by
      intro X hX
      have h1 : aux_sym_8497 * (d + H) ≤ max aux_sym_8497 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + L + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right aux_sym_8497 0)
      calc X ≤ max aux_sym_8497 0 * (d + H) := hX.trans h1
        _ ≤ max aux_sym_8497 0 * ((d + 1) * (1 + L + H)) := h3
        _ = B d * (1 + L + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image (fun i => algebraMap k F (t i)), a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + L + H) := fun a ha h_step_1510 =>
      hB _ (hA E π h_step_45483 hinv a (Set.mem_insert_of_mem _ ha) h_step_1510)
    have hBC : B d * (1 + L + H) ≤ C d * (1 + L + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have h_step_6020 : ∀ c ∈ T, c ∈ π.A := fun c hc => h_step_11632 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := h_step_2826 d E (comp π s) (T.image π.val) rfl
        (fun a ha => aux_eq_zero_lem_371 hπ (h_step_44704 a ha).1 (h_step_44704 a ha).2)
        (fun a ha => aux_iff_lem_1306.2 ⟨h_step_14394 a ha, h_step_11632 (Sum.inl ⟨a, ha⟩)⟩) (mem_of_alg_hom_lem_43 hπ hsk)
        (fun w hw => aux_lem_20108 aux_sym_734 Δ s hπ y T hsk hsx hy0 h_step_48036 h_step_6020 h_step_49637 w
          (fun c hc => hw _ (Finset.mem_image_of_mem _ hc))) a ha
      simp only [aux_eq_lem_15704, hsk] at key
      have hS1 : ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) ≤ r * (B d * (1 + L + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (algebraMap k F (t i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (h_step_11632 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + L + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (h_step_6020 c hc)
        simpa using this
      have hW : 1 + L ≤ 1 + L + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + L + H) := by nlinarith
      have hS : 0 ≤ 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val a)) ≤ aux_sym_2857 d * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (aux_sym_2857 d) 0 * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (aux_sym_2857 d) 0 * ((1 + (r + T.card) * B d) * (1 + L + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (aux_sym_2857 d) 0 * (1 + (r + T.card) * B d) * (1 + L + H) := by ring
        _ ≤ C d * (1 + L + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (h_step_11632 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (h_step_11632 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA E π h_step_45483 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · funext i
    have h1 := aux_sym_6589 i
    rw [h_step_31961, h_step_31961] at h1
    have hmem : f i.succ / f 0 ∈ s.A := h_step_14394 _ (h_step_45996 i)
    have h2 : c * f i.succ = c * f 0 * (f i.succ / f 0) := by field_simp
    rw [h2, aux_lem_585 s (h_step_37704 0) hmem] at h1
    have aux_sym_8036 : y 0 ^ e * s.val (c * f 0) ≠ 0 := by
      rw [← h_step_31961]
      exact h_step_13507
    exact mul_right_cancel₀ aux_sym_8036 (by rw [h1]; ring)

end aux_sym_5167.AuxNs5216
