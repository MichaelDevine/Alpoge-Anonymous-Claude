import Proofs.NumberField.NumberFieldMvpolyMatrixNeZero
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero5
import Proofs.NumberField.NumberFieldPlaceIdealEq2
import Proofs.IntermediateField.IntermediateFieldAlgHomIff

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module Height

namespace aux_sym_5167.AuxNs5216.AuxNs2106

open AuxNs5358

theorem aux_lem_14696 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {ι : Type} (s : Finset ι)
    (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    (∏ i ∈ s, x i) ∈ z.A ∧ z.val (∏ i ∈ s, x i) = ∏ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [z.A.one_mem], by simp [aux_lem_319 z]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨z.A.mul_mem (hx i) ih.1, by rw [aux_lem_585 z (hx i) ih.1, ih.2]⟩

theorem aux_sym_8037 {k K ι : Type} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    (g : ι → K) (hg : ∀ i, g i ∈ E) (h : MvPolynomial ι ℤ) : aeval g h ∈ E := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact E.intCast_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hg i)

theorem aux_sym_2842 {H FS h_step_33533 X Sc aux_sym_7788 aux_sym_3296 L ε m M₁ aux_sym_822 C₁ C₂ cs s p d : ℝ} (hH : 0 ≤ H) (hSc : 0 ≤ Sc)
    (h_step_23726 : 0 ≤ aux_sym_7788) (h_step_13241 : 0 ≤ aux_sym_3296) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hM : 0 ≤ M₁)
    (hcx : 0 ≤ aux_sym_822) (hcs : 0 ≤ cs) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h1 : H ≤ m * FS + C₁ * (d + Sc + aux_sym_3296)) (h2 : FS ≤ h_step_33533 + 2 * aux_sym_7788)
    (h3 : h_step_33533 ≤ ε * X + C₂ * (1 + L)) (h4 : X ≤ M₁ * aux_sym_822 * (d + p * H + aux_sym_7788))
    (h5 : Sc ≤ s * cs * (d + aux_sym_7788)) (hκ : m * ε * M₁ * aux_sym_822 * p ≤ 1 / 2) :
    H ≤ 2 * (m * ε * M₁ * aux_sym_822 * (d + 1) + m * |C₂| + 2 * m + |C₁| * (d + s * cs * (d + 1) + 1)) *
      (1 + L + aux_sym_7788 + aux_sym_3296) := by
  have e1 : C₁ * (d + Sc + aux_sym_3296) ≤ |C₁| * (d + Sc + aux_sym_3296) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : C₂ * (1 + L) ≤ |C₂| * (1 + L) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have aux_sym_7858 : ε * X ≤ ε * (M₁ * aux_sym_822 * (d + p * H + aux_sym_7788)) := mul_le_mul_of_nonneg_left h4 hε
  have aux_sym_755 : m * FS ≤ m * (ε * (M₁ * aux_sym_822 * (d + p * H + aux_sym_7788)) + |C₂| * (1 + L) + 2 * aux_sym_7788) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have aux_sym_6595 : |C₁| * Sc ≤ |C₁| * (s * cs * (d + aux_sym_7788)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have aux_sym_8197 : m * ε * M₁ * aux_sym_822 * p * H ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right hκ hH
  have h_step_33036 : H ≤ 2 * (m * ε * M₁ * aux_sym_822 * (d + aux_sym_7788) + m * |C₂| * (1 + L) + 2 * m * aux_sym_7788 +
      |C₁| * (d + s * cs * (d + aux_sym_7788) + aux_sym_3296)) := by linarith
  have hQ : 1 ≤ 1 + L + aux_sym_7788 + aux_sym_3296 := by linarith
  have aux_sym_1323 : d ≤ d * (1 + L + aux_sym_7788 + aux_sym_3296) := le_mul_of_one_le_right hd hQ
  have aux_sym_1492 : d + aux_sym_7788 ≤ (d + 1) * (1 + L + aux_sym_7788 + aux_sym_3296) := by linarith
  have f1 : m * ε * M₁ * aux_sym_822 * (d + aux_sym_7788) ≤ m * ε * M₁ * aux_sym_822 * ((d + 1) * (1 + L + aux_sym_7788 + aux_sym_3296)) :=
    mul_le_mul_of_nonneg_left aux_sym_1492 (by positivity)
  have f2 : m * |C₂| * (1 + L) ≤ m * |C₂| * (1 + L + aux_sym_7788 + aux_sym_3296) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have aux_sym_2616 : 2 * m * aux_sym_7788 ≤ 2 * m * (1 + L + aux_sym_7788 + aux_sym_3296) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have aux_sym_9157 : s * cs * (d + aux_sym_7788) ≤ s * cs * ((d + 1) * (1 + L + aux_sym_7788 + aux_sym_3296)) :=
    mul_le_mul_of_nonneg_left aux_sym_1492 (by positivity)
  have aux_sym_3991 : |C₁| * (d + s * cs * (d + aux_sym_7788) + aux_sym_3296) ≤
      |C₁| * ((d + s * cs * (d + 1) + 1) * (1 + L + aux_sym_7788 + aux_sym_3296)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

theorem aux_lem_19674 {h H Y aux_sym_7788 aux_sym_3296 L A C₃ p d : ℝ} (hY : Y ≤ p * H + aux_sym_7788)
    (hH : H ≤ 2 * A * (1 + L + aux_sym_7788 + aux_sym_3296)) (hh : h ≤ C₃ * (d + Y)) (h_step_33655 : 0 ≤ Y) (hp : 0 ≤ p)
    (hd : 0 ≤ d) (h_step_23726 : 0 ≤ aux_sym_7788) (h_step_13241 : 0 ≤ aux_sym_3296) (hL : 0 ≤ L) :
    h ≤ |C₃| * (d + 2 * p * A + 1) * (1 + L + aux_sym_7788 + aux_sym_3296) := by
  have hQ : 1 ≤ 1 + L + aux_sym_7788 + aux_sym_3296 := by linarith
  have e1 : C₃ * (d + Y) ≤ |C₃| * (d + Y) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : p * H ≤ p * (2 * A * (1 + L + aux_sym_7788 + aux_sym_3296)) := mul_le_mul_of_nonneg_left hH hp
  have aux_sym_7858 : d ≤ d * (1 + L + aux_sym_7788 + aux_sym_3296) := le_mul_of_one_le_right hd hQ
  have aux_sym_755 : d + Y ≤ (d + 2 * p * A + 1) * (1 + L + aux_sym_7788 + aux_sym_3296) := by linarith
  have aux_sym_6595 : |C₃| * (d + Y) ≤ |C₃| * ((d + 2 * p * A + 1) * (1 + L + aux_sym_7788 + aux_sym_3296)) :=
    mul_le_mul_of_nonneg_left aux_sym_755 (abs_nonneg _)
  linarith

end aux_sym_5167.AuxNs5216.AuxNs2106

namespace aux_sym_5167.AuxNs5216

open AuxNs2106 AuxNs5358

theorem aux_lem_22831 : AuxNs4994 := by
  classical
  intro frames aux_sym_1651 h_step_17348 aux_sym_7231 k K _ _ _ _ Y Δ p m r τ f t hk ht hΔ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨aux_sym_706, hg⟩ := aux_sym_6290 Δ hΔ
  obtain ⟨hτ, aux_sym_8343, -⟩ := aux_sym_1651 k K Y Δ p m τ f hΔ
  obtain ⟨D, r', u, G₁, h_step_54879, S, C₁, hD, hu, h_step_453, h_step_47733⟩ := h_step_17348 k K Y Δ p m τ f hΔ
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  set aux_sym_10772 : Fin r → K := fun l => algebraMap k K (t l) with aux_sym_9582
  set gt : Fin p ⊕ Fin r → K :=
    Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)
  have hfE : ∀ i, f i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have h_step_1651 : ∀ a : k, algebraMap k K a ∈ E := fun a => E.algebraMap_mem a
  have aux_sym_9449 : ∀ l, aux_sym_10772 l ≠ 0 := fun l => (map_ne_zero _).mpr (ht.1.ne_zero l)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases aux_sym_706 (fun l hl => ?_) i
    exact hg.ne_zero l (by simp [hl])
  obtain ⟨P, ι, t₀, ext, h_step_15152, h_step_8562, ht₀, aux_sym_9549⟩ := aux_lem_5438 hk t ht τ f hτ aux_sym_8343 hfne D hD
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => (hu β).1 (by
    unfold aux_sym_343
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])
  have hmem : ∀ β i, ∃ y, ι y = u β i :=
    fun β i => RingHom.mem_range.mp (h_step_15152 _ (h_step_453 _ ((hu β).2 i)))
  choose aux_sym_1326 h_step_15817 using hmem
  have aux_sym_5952 : ∀ β, ι (P.aux_sym_10671 (ext (aux_sym_1326 β))) * ∏ l, aux_sym_10772 l = aux_sym_343 D (u β) := fun β => by
    have e : (fun i => ι (aux_sym_1326 β i)) = u β := funext (h_step_15817 β)
    have := (aux_sym_9549 (aux_sym_1326 β)).2.2
    rwa [e] at this
  have h_step_30447 : ∀ β j, ext (aux_sym_1326 β) j ≠ 0 := by
    intro β j h
    rcases (aux_sym_9549 (aux_sym_1326 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
    · exact hu0 β i (by rw [← h_step_15817, hi, h, map_zero])
    · exact aux_sym_9449 l (by rw [aux_sym_9582]; dsimp only; rw [← ht₀, hl, h, map_zero])
  have h_step_3617 : ∀ β, P.aux_sym_10671 (ext (aux_sym_1326 β)) ≠ 0 :=
    fun β h => (hu β).1 (by rw [← aux_sym_5952 β, h, map_zero, zero_mul])
  obtain ⟨h₁, aux_sym_2308, -, hS⟩ := aux_sym_7231 K (Fin r) aux_sym_10772 (S.image (algebraMap k K)) (by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    exact intermediate_field_alg_hom_lem_7 t ht c)
  have halg : ∀ y ∈ E, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range gt)) y :=
    fun y hy => aux_sym_2550 t ht τ f hτ aux_sym_8343 hg hy
  obtain ⟨h₂, aux_sym_7375, -, hX⟩ :=
    aux_sym_7231 K (Fin p ⊕ Fin r) gt (Finset.univ.image fun i => ι (P.x i)) (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact halg _ (h_step_8562 _))
  set ε : ℝ := 1 / (2 * (m * (P.M + 1) * |aux_sym_7375| * p + 1)) with h_step_14735
  have hε : 0 < ε := by positivity
  have hκ : m * ε * (P.M + 1) * |aux_sym_7375| * p ≤ 1 / 2 := by
    have e : m * ε * (P.M + 1) * |aux_sym_7375| * p =
        (m * (P.M + 1) * |aux_sym_7375| * p) / (2 * (m * (P.M + 1) * |aux_sym_7375| * p + 1)) := by
      rw [h_step_14735]
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r') (fun β => ext (aux_sym_1326 β)) h_step_30447 h_step_3617 ε hε
  have h_step_5577 : ∀ i, gt i ∈ E := by
    rintro (l | l)
    · exact E.div_mem (hfE _) (hfE _)
    · exact h_step_1651 _
  obtain ⟨h_step_49932, hGE, m₁, m₂, m₃, m₄, h_step_46514, h_step_18031, h_step_32304, h_step_21230, h_step_1368, h_step_8115, h_step_26544, m₁₂, h_step_40906, h_step_25468⟩ :
      ∃ G : Finset K, (∀ a ∈ G, a ∈ E) ∧ (∀ i, f i / f 0 ∈ G) ∧ (∀ i, f i ∈ G) ∧ (f 0)⁻¹ ∈ G ∧
        h_step_54879 ⊆ G ∧ (∀ β i, (u β i)⁻¹ ∈ G) ∧ (∀ β, aux_sym_343 D (u β) ∈ G) ∧
        (∀ β, (aux_sym_343 D (u β))⁻¹ ∈ G) ∧ (∀ β, ι (P.aux_sym_10671 (ext (aux_sym_1326 β))) ∈ G) ∧
        (∀ l, aux_sym_10772 l ∈ G) ∧ (∀ l, (aux_sym_10772 l)⁻¹ ∈ G) ∧ (∀ c ∈ S, algebraMap k K c ∈ G) ∧
        ((aeval aux_sym_10772 h₁)⁻¹ ∈ G ∧ (aeval gt h₂)⁻¹ ∈ G) ∧ (∀ i, ι (P.x i) ∈ G) ∧
        ∀ g ∈ G₂, ι g ∈ G := by
    let U : Finset K := Finset.univ.image (fun i => f i / f 0) ∪ Finset.univ.image f ∪
      {(f 0)⁻¹} ∪ h_step_54879 ∪ (Finset.univ.image fun βi : Fin r' × Fin p => (u βi.1 βi.2)⁻¹) ∪
      (Finset.univ.image fun β => aux_sym_343 D (u β)) ∪
      (Finset.univ.image fun β => (aux_sym_343 D (u β))⁻¹) ∪
      (Finset.univ.image fun β => ι (P.aux_sym_10671 (ext (aux_sym_1326 β)))) ∪ Finset.univ.image aux_sym_10772 ∪
      (Finset.univ.image fun l => (aux_sym_10772 l)⁻¹) ∪ S.image (algebraMap k K) ∪
      {(aeval aux_sym_10772 h₁)⁻¹, (aeval gt h₂)⁻¹} ∪ (Finset.univ.image fun i => ι (P.x i)) ∪ G₂.image ι
    refine ⟨U, ?_⟩
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun i => by simp, fun i => by simp, by simp, fun x hx => by simp [hx],
      fun β i => ?_, fun β => by simp, fun β => by simp, fun β => by simp, fun l => by simp,
      fun l => by simp, fun c hc => ?_, by simp, fun i => by simp, fun g hg => ?_⟩
    rotate_left
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inr ⟨(β, i), rfl⟩
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨c, hc, rfl⟩
    · exact Or.inr ⟨g, hg, rfl⟩
    intro a ha
    simp only [or_assoc] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | ha | ⟨βi, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ |
      ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, -, rfl⟩ | rfl | rfl | ⟨i, rfl⟩ | ⟨y, -, rfl⟩
    · exact E.div_mem (hfE _) (hfE _)
    · exact hfE _
    · exact E.inv_mem (hfE _)
    · exact h_step_453 _ ha
    · exact E.inv_mem (h_step_453 _ ((hu _).2 _))
    · rw [← aux_sym_5952]; exact E.mul_mem (h_step_8562 _) (E.prod_mem fun l _ => h_step_1651 _)
    · rw [← aux_sym_5952]; exact E.inv_mem (E.mul_mem (h_step_8562 _) (E.prod_mem fun l _ => h_step_1651 _))
    · exact h_step_8562 _
    · exact h_step_1651 _
    · exact E.inv_mem (h_step_1651 _)
    · exact h_step_1651 _
    · exact E.inv_mem (aux_sym_8037 E aux_sym_10772 (fun l => h_step_1651 _) h₁)
    · exact E.inv_mem (aux_sym_8037 E gt h_step_5577 h₂)
    · exact h_step_8562 _
    · exact h_step_8562 _
  obtain ⟨h₃, C₃, -, hfin⟩ := aux_sym_7231 K (Fin p ⊕ Fin r) gt h_step_49932 fun a ha => halg a (hGE a ha)
  refine ⟨G₁, insert (aeval gt h₃)⁻¹ h_step_49932, fun i => Finset.mem_insert_of_mem (m₁ i), fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨|C₃| * (d + 2 * p * (m * ε * (P.M + 1) * |aux_sym_7375| * (d + 1) + m * |C₂| + 2 * m +
    |C₁| * (d + S.card * |aux_sym_2308| * (d + 1) + 1)) + 1), fun F _ _ z T hd h_step_31253 hG₀ hq h_step_52168 a ha => ?_⟩
  have hA : ∀ a ∈ h_step_49932, a ∈ z.A := fun a h => hG₀ a (Finset.mem_insert_of_mem h)
  have h_step_33235 : (aeval gt h₃)⁻¹ ∈ z.A := hG₀ _ (Finset.mem_insert_self _ _)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA _ (m₂ i)
  have h_step_17869 : (f 0)⁻¹ ∈ z.A := hA _ m₃
  have htA : ∀ l, aux_sym_10772 l ∈ z.A := fun l => hA _ (h_step_1368 l)
  have h_step_19624 : ∀ l, (aux_sym_10772 l)⁻¹ ∈ z.A := fun l => hA _ (h_step_8115 l)
  have h_step_47372 : ∀ i, gt i ∈ z.A := by
    rintro (l | l)
    · exact hA _ (m₁ l.succ)
    · exact htA l
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  obtain ⟨a', b', hH⟩ := h_step_47733 F z T h_step_31253 (fun a h => hA a (m₄ h)) h_step_52168
  have h_step_37652 : ∀ β, ι (P.aux_sym_10671 (ext (aux_sym_1326 β))) ∈ z.A := fun β => hA _ (h_step_21230 β)
  have aux_sym_6822 := le_of_number_field_place_lem_14 (fun β => z.val (aux_sym_343 D (u β)))
    (fun β => z.val (ι (P.aux_sym_10671 (ext (aux_sym_1326 β))))) (fun β i => z.val (u β i))
    (fun β j => z.val (ι (ext (aux_sym_1326 β) j))) (fun l => z.val (aux_sym_10772 l))
    (fun l => aux_lem_253 z (aux_sym_9449 l) (htA l) (h_step_19624 l))
    (fun β => aux_lem_253 z (hu β).1 (hA _ (h_step_18031 β)) (hA _ (h_step_32304 β)))
    (fun β i => aux_lem_253 z (hu0 β i) (hA _ (m₄ ((hu β).2 i))) (hA _ (h_step_46514 β i)))
    (fun β => by
      rw [← aux_sym_5952 β, aux_lem_585 z (h_step_37652 β) (aux_lem_14696 z Finset.univ aux_sym_10772 htA).1,
        (aux_lem_14696 z Finset.univ aux_sym_10772 htA).2])
    (fun β j => by
      rcases (aux_sym_9549 (aux_sym_1326 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨i, by rw [← h_step_15817, hi]⟩
      · exact Or.inr ⟨l, by rw [← hl, ht₀]⟩) a' b'
  have h_step_41594 := hC₂ F hd (pull ι z) (fun g hg => show ι g ∈ z.A from hA _ (h_step_25468 g hg))
    (fun q => by change ι (q : P.K) ∈ z.A; rw [map_ratCast]; exact hq q) a' b'
  simp only [eq_of_ring_hom_lem_436] at h_step_41594
  have aux_sym_10642 : z.val (f 0) * z.val (f 0)⁻¹ = 1 := by
    rw [← aux_lem_585 z (hfA 0) h_step_17869, mul_inv_cancel₀ aux_sym_706, aux_lem_319]
  set H := logHeight fun i => z.val (f i)
  have hgh : ∀ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ H := fun l => by
    have h_step_13826 : z.val (f l.succ / f 0) = z.val (f l.succ) / z.val (f 0) := by
      rw [div_eq_mul_inv, aux_lem_585 z (hfA _) h_step_17869, eq_div_iff (left_ne_zero_of_mul_eq_one aux_sym_10642),
        mul_assoc, mul_comm (z.val (f 0)⁻¹), aux_sym_10642, mul_one]
    rw [h_step_13826, logHeight₁_div_eq_logHeight]
    have : ![z.val (f l.succ), z.val (f 0)] = (fun i => z.val (f i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  set aux_sym_7788 := ∑ l, logHeight₁ (z.val (aux_sym_10772 l))
  have hY : ∑ i, logHeight₁ (z.val (gt i)) ≤ p * H + aux_sym_7788 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ ∑ _l : Fin p, H :=
      Finset.sum_le_sum fun l _ => hgh l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact add_le_add h1 le_rfl
  have h_step_33655 : 0 ≤ ∑ i, logHeight₁ (z.val (gt i)) :=
    Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have h_step_23726 : 0 ≤ aux_sym_7788 := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have h_step_42629 : logHeight (fun i => z.val (ι (P.x i))) ≤ (P.M + 1) * |aux_sym_7375| * (d + p * H + aux_sym_7788) := by
    refine (sum_le_lem_110 _).trans ?_
    have hi : ∀ i, logHeight₁ (z.val (ι (P.x i))) ≤ |aux_sym_7375| * (d + p * H + aux_sym_7788) := fun i => by
      have := hX F z h_step_47372 (hA _ m₁₂.2) (ι (P.x i))
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        (hA _ (h_step_40906 i))
      rw [hdR] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h_step_43592 : ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ S.card * |aux_sym_2308| * (d + aux_sym_7788) := by
    have hi : ∀ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ |aux_sym_2308| * (d + aux_sym_7788) := fun c hc => by
      have := hS F z htA (hA _ m₁₂.1) (algebraMap k K c)
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc)))
        (hA _ (h_step_26544 c hc))
      rw [hdR] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have h_step_14704 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  rw [hdR] at hH
  have habs := aux_sym_2842 (logHeight_nonneg _) (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_step_23726
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_step_14704 hε.le (Nat.cast_nonneg m)
    (by positivity) (abs_nonneg aux_sym_7375) (abs_nonneg aux_sym_2308) (Nat.cast_nonneg _) (Nat.cast_nonneg d) hH aux_sym_6822
    h_step_41594 h_step_42629 h_step_43592 hκ
  have aux_sym_8343 := hfin F z h_step_47372 h_step_33235 a (Finset.mem_insert.mp ha) (hG₀ a ha)
  rw [hdR] at aux_sym_8343
  have := aux_lem_19674 hY habs aux_sym_8343 h_step_33655 (Nat.cast_nonneg p) (Nat.cast_nonneg d) h_step_23726
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) h_step_14704
  convert this using 1

end aux_sym_5167.AuxNs5216
