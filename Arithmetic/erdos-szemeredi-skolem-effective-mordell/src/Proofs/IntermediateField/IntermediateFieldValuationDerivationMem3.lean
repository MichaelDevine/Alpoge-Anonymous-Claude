module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerMem2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4311
open Dual IntermediateField
open scoped NNReal

variable {F : Type} [Field F] [Algebra aux_sym_7787 F]

theorem alg_hom_subfield_mem_lem_2 (K : Subfield F) (hK : adjoin aux_sym_7787 (K : Set F) = ⊤) (y : F) :
    ∃ C : Finset aux_sym_7787, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap aux_sym_7787 F '' C) := by
  classical
  have mono : ∀ {C C' : Finset aux_sym_7787}, C ⊆ C' → Subfield.closure ((K : Set F) ∪ algebraMap aux_sym_7787 F '' C) ≤
      Subfield.closure ((K : Set F) ∪ algebraMap aux_sym_7787 F '' C') := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))
  let S : Subfield F :=
    { carrier := {y | ∃ C : Finset aux_sym_7787, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap aux_sym_7787 F '' C)}
      mul_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', mul_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      one_mem' := ⟨∅, one_mem _⟩
      add_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', add_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      zero_mem' := ⟨∅, zero_mem _⟩
      neg_mem' := fun ⟨C, hC⟩ => ⟨C, neg_mem hC⟩
      inv_mem' := fun _ ⟨C, hC⟩ => ⟨C, inv_mem hC⟩ }
  have hle : Subfield.closure (Set.range (algebraMap aux_sym_7787 F) ∪ (K : Set F)) ≤ S := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact ⟨{c}, Subfield.subset_closure (Or.inr ⟨c, by simp, rfl⟩)⟩
    · intro y hy
      exact ⟨∅, Subfield.subset_closure (Or.inl hy)⟩
  have hy : y ∈ (adjoin aux_sym_7787 (K : Set F)).toSubfield := by rw [hK]; trivial
  rw [adjoin_toSubfield] at hy
  exact hle hy

def AuxNs6249 (v : Valuation F ℝ≥0) (K : Subfield F) (ω : Ω[F⁄aux_sym_7787]) : Prop :=
  ∃ (n : ℕ) (c k : Fin n → F), (∀ i, v (c i) ≤ 1) ∧ (∀ i, k i ∈ K ∧ v (k i) ≤ 1) ∧
    ω = ∑ i, c i • KaehlerDifferential.D aux_sym_7787 F (k i)

section AuxNs6249
variable {v : Valuation F ℝ≥0} {K : Subfield F}

theorem AuxNs6249.aux_sym_256 : AuxNs6249 v K 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem AuxNs6249.aux_lem_528 {k : F} (hk : k ∈ K) (aux_sym_6589 : v k ≤ 1) :
    AuxNs6249 v K (KaehlerDifferential.D aux_sym_7787 F k) :=
  ⟨1, fun _ => 1, fun _ => k, fun _ => by simp, fun _ => ⟨hk, aux_sym_6589⟩, by simp⟩

theorem AuxNs6249.add {ω ω' : Ω[F⁄aux_sym_7787]} (h : AuxNs6249 v K ω) (h' : AuxNs6249 v K ω') :
    AuxNs6249 v K (ω + ω') := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  obtain ⟨n', c', k', hc', hk', rfl⟩ := h'
  refine ⟨n + n', Fin.append c c', Fin.append k k', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hk, hk']
  · simp [Fin.sum_univ_add]

theorem AuxNs6249.smul {ω : Ω[F⁄aux_sym_7787]} {a : F} (ha : v a ≤ 1) (h : AuxNs6249 v K ω) :
    AuxNs6249 v K (a • ω) := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  refine ⟨n, fun i => a * c i, k, fun i => ?_, hk, ?_⟩
  · rw [v.map_mul]; exact mul_le_one₀ ha zero_le' (hc i)
  · simp [Finset.smul_sum, mul_smul]

theorem AuxNs6249.aux_sym_60 {ω ω' : Ω[F⁄aux_sym_7787]} (h : AuxNs6249 v K ω) (h' : AuxNs6249 v K ω') :
    AuxNs6249 v K (ω - ω') := by
  rw [sub_eq_add_neg, ← neg_one_smul F ω']
  exact h.add (h'.smul (by simp))

theorem kaehler_le_of_alg_hom_subring_lem {L' : Subfield aux_sym_7787} {y : F}
    (hy : y ∈ Subring.closure ((AlgHom.id aux_sym_7787 F) '' {x ∈ K | v (AlgHom.id aux_sym_7787 F x) ≤ 1} ∪
      (Algebra.ofId aux_sym_7787 F) '' {c ∈ L' | v (Algebra.ofId aux_sym_7787 F c) ≤ 1})) :
    v y ≤ 1 ∧ AuxNs6249 v K (KaehlerDifferential.D aux_sym_7787 F y) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨x, ⟨hxK, hxv⟩, rfl⟩ | ⟨c, ⟨-, h_step_8070⟩, rfl⟩
    · simp only [AlgHom.id_apply] at hxv ⊢
      exact ⟨hxv, AuxNs6249.aux_lem_528 hxK hxv⟩
    · simp only [Algebra.ofId_apply] at h_step_8070 ⊢
      exact ⟨h_step_8070, by rw [Derivation.map_algebraMap]; exact AuxNs6249.aux_sym_256⟩
  | zero => exact ⟨by simp, by rw [map_zero]; exact AuxNs6249.aux_sym_256⟩
  | one => exact ⟨by simp, by rw [Derivation.map_one_eq_zero]; exact AuxNs6249.aux_sym_256⟩
  | add x y _ _ hx hy =>
    exact ⟨(v.map_add x y).trans (max_le hx.1 hy.1), by rw [map_add]; exact hx.2.add hy.2⟩
  | neg x _ hx =>
    exact ⟨by rw [v.map_neg]; exact hx.1, by rw [map_neg, ← neg_one_smul F]; exact hx.2.smul (by simp)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by rw [v.map_mul]; exact mul_le_one₀ hx.1 zero_le' hy.1, ?_⟩
    rw [Derivation.leibniz]
    exact (hy.2.smul hx.1).add (hx.2.smul hy.1)

end AuxNs6249

theorem det_le_of_valuation_matrix_lem (v : Valuation F ℝ≥0) {g : ℕ} (a : Matrix (Fin g) (Fin g) F)
    (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine v.map_sum_le fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;>
    simp only [one_smul, Units.neg_smul, Valuation.map_neg, map_prod] <;>
    exact Finset.prod_le_one fun i _ => h _ _

theorem le_of_valuation_nnreal_lem_7 (v : Valuation F ℝ≥0) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, 1 ≤ v (f i) := by
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have := v.map_sum_lt one_ne_zero aux_sym_8036
  rw [h, v.map_one] at this
  exact lt_irrefl _ this

theorem aux_eq_lem_15464 {g : ℕ} (φ : F) (x : Fin g → F) : aux_sym_198 aux_sym_7787 φ x = φ • aux_sym_198 aux_sym_7787 1 x := by
  simp [aux_sym_198]

theorem aux_lem_24681 (facts : AuxStruct299) (h_step_15425 : AuxNs747) (hA : subfieldFinsetDef) (hD : subfieldDef_15) :
    AuxNs4311 := by
  intro F _ _ s v g φ x L K π t hL h_step_10879 hLK h_step_21305 hadj h_step_15997 hxK hx hφ hnorm
  classical
  unfold AuxNs2493 at h_step_21305
  obtain ⟨h_step_12597, T, ψ, hT, aux_sym_4336, rfl⟩ := hnorm
  have hconst : ∀ c, v (algebraMap aux_sym_7787 F c) = s.v c := h_step_12597.const
  have h_step_37623 : AuxNs2493 s s.v L π := by
    refine ⟨h_step_10879, h_step_21305.2.1, h_step_21305.2.2.1, fun c hc hc0 => ?_⟩
    obtain ⟨n, hn⟩ := h_step_21305.2.2.2 _ (hLK c hc) ((map_ne_zero (algebraMap aux_sym_7787 F)).2 hc0)
    exact ⟨n, by rw [← hconst]; exact hn⟩
  choose C hC using fun j => alg_hom_subfield_mem_lem_2 K hadj (T j)
  obtain ⟨L', π', h_step_41376, h_step_8878, h_step_38568⟩ := hA s L π (Finset.univ.biUnion C) h_step_37623
  have h_step_27722 : valuationAlgHomNnrealDef s v := by
    refine ⟨hconst, fun y => ?_⟩
    obtain ⟨K₀, π₀, hy, -, -, -, hK₀⟩ := h_step_12597.level {y}
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    obtain ⟨n, hn⟩ := hK₀ y (hy (Finset.mem_coe.2 (Finset.mem_singleton_self y))) hy0
    exact ⟨π₀ ^ n, by rw [hn, map_zpow₀]⟩
  have h_step_31574 : aux_sym_311 s v (AlgHom.id aux_sym_7787 F) (Algebra.ofId aux_sym_7787 F) := by
    intro n y hy e
    have := hy e
    simp only [AlgHom.id_apply, Algebra.ofId_apply, hconst] at this ⊢
    rw [← this]
    congr 1
    simp [Algebra.smul_def, mul_comm]
  have ha : aux_sym_6637 v (AlgHom.id aux_sym_7787 F) = v := Valuation.ext fun _ => rfl
  have hb : aux_sym_6637 v (Algebra.ofId aux_sym_7787 F) = s.v := Valuation.ext fun c => hconst c
  obtain ⟨-, h_step_43002⟩ := h_step_15425 F aux_sym_7787 F (AlgHom.id aux_sym_7787 F) (Algebra.ofId aux_sym_7787 F) s v h_step_27722 L K L' π π' h_step_31574 hL h_step_10879
    hLK (fun c hc => h_step_41376 hc) (by rw [ha]; exact h_step_21305) (by rw [hb]; exact h_step_38568)
  have h_step_26873 : ∀ j, AuxNs6249 v K (KaehlerDifferential.D aux_sym_7787 F (T j)) := by
    intro j
    have hmem : T j ∈ Subfield.closure ((AlgHom.id aux_sym_7787 F) '' K ∪ (Algebra.ofId aux_sym_7787 F) '' L') := by
      refine Subfield.closure_mono (Set.union_subset_union ?_ ?_) (hC j)
      · intro y hy; exact ⟨y, hy, rfl⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨c, h_step_8878 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hc⟩), rfl⟩
    obtain ⟨p, hp, q, hq, aux_sym_1386, hpq⟩ := h_step_43002 (T j) hmem (hT.mem j)
    have hp' := kaehler_le_of_alg_hom_subring_lem hp
    have hq' := kaehler_le_of_alg_hom_subring_lem hq
    have aux_sym_2439 : q ≠ 0 := fun h => by simp [h] at aux_sym_1386
    have hD : KaehlerDifferential.D aux_sym_7787 F (T j) =
        q⁻¹ • (KaehlerDifferential.D aux_sym_7787 F p - T j • KaehlerDifferential.D aux_sym_7787 F q) := by
      rw [← hpq, Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ aux_sym_2439, one_smul]
    rw [hD]
    exact (hp'.2.aux_sym_60 (hq'.2.smul (hT.mem j))).smul (by rw [map_inv₀, aux_sym_1386, inv_one])
  choose n c k hc hk h_step_24382 using h_step_26873
  have aux_sym_4200 : aux_sym_198 aux_sym_7787 1 T = ∑ r : (∀ j, Fin (n j)), (∏ j, c j (r j)) • aux_sym_198 aux_sym_7787 1 (fun j => k j (r j)) := by
    simp only [aux_sym_198, one_smul]
    rw [show (fun i => KaehlerDifferential.D aux_sym_7787 F (T i)) =
      fun i => ∑ m, c i m • KaehlerDifferential.D aux_sym_7787 F (k i m) from funext h_step_24382]
    have key := (exteriorPower.ιMulti F g (M := Ω[F⁄aux_sym_7787])).toMultilinearMap.map_sum
      (fun i m => c i m • KaehlerDifferential.D aux_sym_7787 F (k i m))
    simp only [AlternatingMap.coe_multilinearMap] at key
    rw [key]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (exteriorPower.ιMulti F g (M := Ω[F⁄aux_sym_7787])).toMultilinearMap.map_smul_univ _ _
  have h_step_4656 : ∀ r : (∀ j, Fin (n j)), ∃ J : F, v J ≤ 1 ∧
      aux_sym_198 aux_sym_7787 1 (fun j => k j (r j)) = J • aux_sym_198 aux_sym_7787 1 T := by
    intro r
    choose a ha h_step_47264 using fun i => hT.span (k i (r i)) (hk i (r i)).2
    refine ⟨(Matrix.of a).det, det_le_of_valuation_matrix_lem v _ fun i j => ha i j, ?_⟩
    rw [(facts.aux_sym_7109 aux_sym_7787 F g T).1 1 _ (Matrix.of a) h_step_47264, one_mul, aux_eq_lem_15464]
  choose J h_step_19878 aux_sym_5952 using h_step_4656
  have h1 : aux_sym_198 aux_sym_7787 1 T ≠ 0 := (facts.aux_sym_7109 aux_sym_7787 F g T).2.1.1 hT.basis.1
  have hsum : ∑ r, (∏ j, c j (r j)) * J r = 1 := by
    have h2 : aux_sym_198 aux_sym_7787 1 T = (∑ r, (∏ j, c j (r j)) * J r) • aux_sym_198 aux_sym_7787 1 T := by
      conv_lhs => rw [aux_sym_4200]
      simp only [aux_sym_5952, smul_smul, Finset.sum_smul]
    have h3 : (1 - ∑ r, (∏ j, c j (r j)) * J r) • aux_sym_198 aux_sym_7787 1 T = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h1)).symm
  obtain ⟨r, -, hr⟩ := le_of_valuation_nnreal_lem_7 v Finset.univ _ hsum
  have h_step_27904 : v (J r) = 1 := by
    refine le_antisymm (h_step_19878 r) (hr.trans ?_)
    rw [v.map_mul]
    refine mul_le_of_le_one_left zero_le' ?_
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => hc j (r j)
  have h_step_35628 : J r ≠ 0 := fun h => by simp [h] at h_step_27904
  have hf1 : aux_sym_198 aux_sym_7787 1 (fun j => k j (r j)) ≠ 0 := by rw [aux_sym_5952 r]; exact smul_ne_zero h_step_35628 h1
  have hfb : AuxNs146 aux_sym_7787 (fun j => k j (r j)) :=
    ((facts.aux_sym_7109 aux_sym_7787 F g x).2.2 hx).2.1 _ ((facts.aux_sym_7109 aux_sym_7787 F g _).2.1.2 hf1)
  obtain ⟨ψ', h_step_38027, hψ'⟩ := hD facts.aux_sym_7109 facts.aux_sym_2426 F K g φ x (fun j => k j (r j)) h_step_15997 hxK
    (fun j => (hk j (r j)).1) hfb
  have hT' : aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 (ψ / J r) (fun j => k j (r j)) := by
    rw [aux_sym_4336, aux_eq_lem_15464 ψ T, aux_eq_lem_15464 (ψ / J r), aux_sym_5952 r, smul_smul, div_mul_cancel₀ _ h_step_35628]
  have h_step_44812 : ψ' = ψ / J r := (((facts.aux_sym_7109 aux_sym_7787 F g _).2.2 hfb).1 (aux_sym_198 aux_sym_7787 φ x)).unique hψ' hT'
  have hx1 : aux_sym_198 aux_sym_7787 1 x ≠ 0 := (facts.aux_sym_7109 aux_sym_7787 F g x).2.1.1 hx.1
  have h_step_32976 : ψ' ≠ 0 := by
    rintro h0
    rw [h0, aux_eq_lem_15464 (0 : F), zero_smul, aux_eq_lem_15464 φ x] at hψ'
    exact smul_ne_zero hφ hx1 hψ'
  obtain ⟨m, hm⟩ := h_step_21305.2.2.2 ψ' h_step_38027 h_step_32976
  refine ⟨m, ?_⟩
  rw [← hm, h_step_44812, map_div₀, h_step_27904, div_one]

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs4311

namespace aux_sym_5167.aux_sym_6953.AuxNs4104

public theorem aux_lem_26446 : auxDef_6323 := fun facts h_step_15425 =>
  AuxNs4311.aux_lem_24681 facts h_step_15425 AuxNs4311.aux_lem_6726 AuxNs4311.aux_lem_31324

end aux_sym_5167.aux_sym_6953.AuxNs4104
