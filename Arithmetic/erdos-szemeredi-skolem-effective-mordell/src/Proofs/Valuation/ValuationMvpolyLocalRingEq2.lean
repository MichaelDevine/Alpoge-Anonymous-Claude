module
public import Proofs.General.AuxDefs20
public import Proofs.Polynomial.PolyRingHomAlgHom6
public import Proofs.IntermediateField.IntermediateFieldMvpolyLocalization
public import Proofs.Valuation.ValuationMvpolyLocalRingEq
public import Proofs.IntermediateField.IntermediateFieldValuationMvpoly26
public import Proofs.Valuation.ValuationMvpolyPolyEq4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6310
open Dual IsLocalRing
open scoped NNReal

section AuxNs1836
variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

private theorem aux_eq_lem_16103 {x : Φ} (h : w x ≤ 1) : aux_decl_974 w x = residue w.valuationSubring ⟨x, h⟩ := dif_pos h

private theorem aux_eq_zero_lem_2167 {x : Φ} (h : ¬w x ≤ 1) : aux_decl_974 w x = 0 := dif_neg h

private theorem aux_lem_28963 {x : Φ} (h : w x ≤ 1) : aux_decl_974 w x = 0 ↔ w x < 1 := by
  rw [aux_eq_lem_16103 w h, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem aux_eq_zero_lem_1071 : aux_decl_974 w 0 = 0 := (aux_lem_28963 w (by simp)).2 (by simp)

private theorem aux_eq_lem_7411 : aux_decl_974 w 1 = 1 := by
  rw [aux_eq_lem_16103 w (by simp)]
  exact map_one (residue w.valuationSubring)

private theorem aux_eq_lem_8275 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    aux_decl_974 w (x + y) = aux_decl_974 w x + aux_decl_974 w y := by
  rw [aux_eq_lem_16103 w hx, aux_eq_lem_16103 w hy, aux_eq_lem_16103 w ((w.map_add x y).trans (max_le hx hy))]
  exact map_add (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem aux_eq_lem_5377 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    aux_decl_974 w (x * y) = aux_decl_974 w x * aux_decl_974 w y := by
  rw [aux_eq_lem_16103 w hx, aux_eq_lem_16103 w hy, aux_eq_lem_16103 w ((w.map_mul x y).trans_le (mul_le_one' hx hy))]
  exact map_mul (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem aux_eq_lem_6373 {x : Φ} (hx : w x ≤ 1) : aux_decl_974 w (-x) = -aux_decl_974 w x := by
  rw [aux_eq_lem_16103 w hx, aux_eq_lem_16103 w (by rwa [Valuation.map_neg])]
  exact map_neg (residue w.valuationSubring) ⟨x, hx⟩

private theorem aux_iff_lem_135 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    aux_decl_974 w x = aux_decl_974 w y ↔ w (x - y) < 1 := by
  have hxy : w (x - y) ≤ 1 := (w.map_sub x y).trans (max_le hx hy)
  rw [← aux_lem_28963 w hxy, sub_eq_add_neg, aux_eq_lem_8275 w hx (by rwa [Valuation.map_neg]), aux_eq_lem_6373 w hy,
    ← sub_eq_add_neg, sub_eq_zero]

private theorem aux_mem_lem_66 {S : Set Φ} {x : Φ} (hx : x ∈ S) : aux_decl_974 w x ∈ subfieldDef_10 w S := by
  by_cases h : w x ≤ 1
  · exact Subfield.subset_closure ⟨x, ⟨hx, h⟩, rfl⟩
  · rw [aux_eq_zero_lem_2167 w h]
    exact zero_mem _

end AuxNs1836

section Map
variable {F Φ : Type} [Field F] [Field Φ] (v : Valuation F ℝ≥0) (w : Valuation Φ ℝ≥0) (l : F →+* Φ)
  (hl : ∀ x, w (l x) = v x)

def ringHomDef_23 : v.valuationSubring →+* w.valuationSubring where
  toFun x := ⟨l x.1, show w (l x.1) ≤ 1 by rw [hl]; exact x.2⟩
  map_one' := Subtype.ext (map_one l)
  map_mul' x y := Subtype.ext (map_mul l x.1 y.1)
  map_zero' := Subtype.ext (map_zero l)
  map_add' x y := Subtype.ext (map_add l x.1 y.1)

instance : IsLocalHom (ringHomDef_23 v w l hl) := ⟨fun x hx => by
  by_contra h
  have h1 : x ∈ maximalIdeal v.valuationSubring := (mem_maximalIdeal x).2 h
  rw [Valuation.mem_maximalIdeal_iff] at h1
  have h2 : ringHomDef_23 v w l hl x ∈ maximalIdeal w.valuationSubring := by
    rw [Valuation.mem_maximalIdeal_iff]
    show w (l x.1) < 1
    rw [hl]
    exact h1
  exact (mem_maximalIdeal _).1 h2 hx⟩

def ringHomDef_133 : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring :=
  ResidueField.map (ringHomDef_23 v w l hl)

private theorem aux_eq_lem_6399 (x : F) : ringHomDef_133 v w l hl (aux_decl_974 v x) = aux_decl_974 w (l x) := by
  by_cases h : v x ≤ 1
  · rw [aux_eq_lem_16103 v h, aux_eq_lem_16103 w (show w (l x) ≤ 1 by rw [hl]; exact h), ringHomDef_133,
      ResidueField.map_residue]
    rfl
  · rw [aux_eq_zero_lem_2167 v h, aux_eq_zero_lem_2167 w (by rwa [hl]), map_zero]

end Map

theorem aux_lem_20674 (h_step_206 : AuxNs5716) : auxDef_2121 := by
  intro facts hPL hFG aux_sym_2575 h_step_41516 h_step_54226 hLP F Φ _ _ _ _ a b c s w g hab hw h_step_31574 h_step_46628 h_step_24844 aux_sym_6672
  classical
  obtain ⟨aux_sym_3156, h_step_31216⟩ := h_step_46628
  obtain ⟨aux_sym_3296, h_step_13241⟩ := h_step_24844
  have h_step_47651 : ∀ j, w (a (aux_sym_3156 j)) ≤ 1 := fun j => h_step_31216.frame.mem j
  have h_step_39800 : ∀ j, w (c (aux_sym_3296 j)) ≤ 1 := fun j => h_step_13241.frame.mem j
  set K := subfieldDef_10 w (Set.range (b : F →+* Φ)) with hK
  have hind : AlgebraicIndependent K (aux_decl_974 w ∘ a ∘ aux_sym_3156) :=
    (aux_lem_23158 F Φ b w g (a ∘ aux_sym_3156) h_step_47651).mp ((aux_sym_2575 F F Φ a b s w hw h_step_31574).2.1 g aux_sym_3156 h_step_31216.aux_sym_3533)
  have h_step_32633 : ¬AlgebraicIndependent K (aux_decl_974 w ∘ c ∘ aux_sym_3296) := fun h =>
    aux_sym_6672 (hFG F F Φ c b s w hw g aux_sym_3296 ⟨aux_sym_3296, h_step_13241⟩ ((aux_lem_23158 F Φ b w g (c ∘ aux_sym_3296) h_step_39800).mpr h))
  obtain ⟨κ', i, h_step_31491, h_step_2125, hclosed, aux_sym_6778⟩ := aux_lem_6331 _ K g _ _ hind h_step_32633
  have h_step_21914 : ∀ f, w (c f) ≤ 1 → aux_decl_974 w (c f) ∈ κ' := fun f hf =>
    hclosed _ (aux_lem_8113 (Subfield.closure_le.mpr h_step_2125) (h_step_206 F Φ c s w g aux_sym_3296 h_step_13241 f hf))
  obtain ⟨Ω, _, _, _, w₀, l, S, hw₀, hl, hres, hS⟩ :=
    aux_lem_8149 facts.aux_sym_7665 facts.aux_sym_7485 Φ s w hw
  have hl' : ∀ x, w₀ (l x) = w x := fun x => DFunLike.congr_fun hl x
  set θ := ringHomDef_133 w w₀ (l : Φ →+* Ω) hl' with h_step_34178
  have hθ : ∀ x, θ (aux_decl_974 w x) = aux_decl_974 w₀ (l x) := aux_eq_lem_6399 w w₀ (l : Φ →+* Ω) hl'
  have hS1 : w₀ S ≤ 1 := by
    have h := hS (MvPolynomial.X 0)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have h_step_7625 : Transcendental (subfieldDef_10 w₀ (Set.range (l : Φ →+* Ω))) (aux_decl_974 w₀ S) :=
    algebraicIndependent_unique_type_iff.mp
      ((aux_lem_23158 Φ Ω l w₀ 1 ![S] (fun j => by rw [Subsingleton.elim j 0]; exact hS1)).mp hS)
  have h_step_30164 : θ.fieldRange ≤ subfieldDef_10 w₀ (Set.range (l : Φ →+* Ω)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := residue_surjective z
    have hx : residue w.valuationSubring x = aux_decl_974 w x := (aux_eq_lem_16103 w x.2).symm
    rw [hx, hθ]
    exact aux_mem_lem_66 w₀ ⟨(x : Φ), rfl⟩
  have h_step_17491 : Transcendental θ.fieldRange (aux_decl_974 w₀ S) := fun h => h_step_7625 (aux_lem_8113 h_step_30164 h)
  haveI := hres
  obtain ⟨ι, h_step_21416, h_step_3491⟩ := aux_lem_3132 _ _ κ' (aux_decl_974 w (a (aux_sym_3156 i))) θ (aux_decl_974 w₀ S) aux_sym_6778 h_step_17491
  have h_step_49299 : ∀ x, aux_decl_974 w x ∈ κ' → ι (aux_decl_974 w x) = aux_decl_974 w₀ (l x) := fun x hx => by
    rw [h_step_21416 _ hx, hθ]
  have h_step_25460 : ∀ e, ι (aux_decl_974 w (b e)) = aux_decl_974 w₀ (l (b e)) := fun e =>
    h_step_49299 _ (h_step_31491 (aux_mem_lem_66 w ⟨e, rfl⟩))
  let ιF : (aux_sym_6637 w a).valuationSubring →+* ResidueField w₀.valuationSubring :=
    ι.comp ((residue w.valuationSubring).comp (ringHomDef_23 (aux_sym_6637 w a) w (a : F →+* Φ) fun _ => rfl))
  have h_step_11608 : ∀ x : (aux_sym_6637 w a).valuationSubring, w (a x) ≤ 1 := fun x => x.2
  have h_step_34988 : ∀ x : (aux_sym_6637 w a).valuationSubring, ιF x = ι (aux_decl_974 w (a x)) := fun x => by
    show ι (residue _ _) = _
    rw [aux_eq_lem_16103 w (h_step_11608 x)]
    rfl
  obtain ⟨a', h_step_40653, h_step_38916⟩ := hLP F s (aux_sym_6637 w a) g Ω w₀ ιF ⟨aux_sym_3156, h_step_31216⟩ hw₀
    (fun x => by rw [h_step_34988, map_eq_zero_iff ι ι.injective]; exact aux_lem_28963 w (h_step_11608 x))
    (fun q h h' => by
      rw [h_step_34988]
      show ι (aux_decl_974 w (a (algebraMap aux_sym_7787 F q))) = _
      rw [a.commutes, ← b.commutes, h_step_25460, b.commutes, l.commutes,
        aux_eq_lem_16103 w₀ (h' : w₀ (algebraMap aux_sym_7787 Ω q) ≤ 1)])
  have h_step_54116 : ∀ x, w₀ (a' x) = w (a x) := fun x => DFunLike.congr_fun h_step_40653 x
  have h_step_6274 : ∀ x, w (a x) ≤ 1 → aux_decl_974 w₀ (a' x) = ι (aux_decl_974 w (a x)) := fun x hx => by
    have hx' : w₀ (a' x) ≤ 1 := by rw [h_step_54116]; exact hx
    rw [aux_eq_lem_16103 w₀ hx', ← h_step_38916 x hx hx']
    exact h_step_34988 ⟨x, hx⟩
  let lb : F →+* Ω := ((l.comp b : F →ₐ[aux_sym_7787] Ω) : F →+* Ω)
  have h_step_32054 : K ≤ (subfieldDef_10 w₀ (Set.range lb)).comap ι := Subfield.closure_le.mpr (by
    rintro _ ⟨x, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    show ι (aux_decl_974 w (b e)) ∈ subfieldDef_10 w₀ (Set.range lb)
    rw [h_step_25460]
    exact aux_mem_lem_66 w₀ ⟨e, rfl⟩)
  have h_step_47151 : subfieldDef_10 w₀ (Set.range lb) ≤ K.map ι := Subfield.closure_le.mpr (by
    rintro _ ⟨y, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    exact ⟨aux_decl_974 w (b e), aux_mem_lem_66 w ⟨e, rfl⟩, h_step_25460 e⟩)
  let aux_sym_4889 : K →+* subfieldDef_10 w₀ (Set.range lb) :=
    { toFun := fun k => ⟨ι k, h_step_32054 k.2⟩, map_one' := Subtype.ext (map_one ι),
      map_mul' := fun x y => Subtype.ext (map_mul ι x.1 y.1), map_zero' := Subtype.ext (map_zero ι),
      map_add' := fun x y => Subtype.ext (map_add ι x.1 y.1) }
  have hfK : Function.Surjective aux_sym_4889 := fun y => by
    obtain ⟨k, hk, h_step_1474⟩ := h_step_47151 y.2
    exact ⟨⟨k, hk⟩, Subtype.ext h_step_1474⟩
  have h_step_12445 : aux_decl_974 w₀ ∘ a' ∘ aux_sym_3156 = ι ∘ (aux_decl_974 w ∘ a ∘ aux_sym_3156) := funext fun j => h_step_6274 _ (h_step_47651 j)
  have h_step_54567 : valuationRingHomAlgHomDef_2 (l.comp b) w₀ (a' ∘ aux_sym_3156) := by
    refine (aux_lem_23158 F Ω lb w₀ g (a' ∘ aux_sym_3156) (fun j => (h_step_54116 _).trans_le (h_step_47651 j))).mpr ?_
    rw [h_step_12445]
    exact hind.ringHom_of_comp_eq aux_sym_4889 ι hfK ι.injective (RingHom.ext fun _ => rfl)
  have h_step_17086 : valuationNnrealDef_12 s g (aux_sym_6637 w₀ a') := by rw [h_step_40653]; exact ⟨aux_sym_3156, h_step_31216⟩
  have h_step_51927 : aux_sym_311 s w₀ a' (l.comp b) := hFG F F Ω a' (l.comp b) s w₀ hw₀ g aux_sym_3156 h_step_17086 h_step_54567
  have hdisj : AuxNs412 a' (l.comp b) := (aux_sym_2575 F F Ω a' (l.comp b) s w₀ hw₀ h_step_51927).2.2 g h_step_17086
  obtain ⟨l', hl'a, h_step_19026⟩ := ((hPL F F).2 Ω a' (l.comp b)).2.2 Φ a b hab hdisj
  have hla : ∀ x, l' (a x) = a' x := fun x => DFunLike.congr_fun hl'a x
  have hlb : ∀ x, l' (b x) = l (b x) := fun x => DFunLike.congr_fun h_step_19026 x
  have hw' : valuationAlgHomNnrealDef s (aux_sym_6637 w₀ l') :=
    ⟨fun q => by show w₀ (l' _) = _; rw [l'.commutes]; exact hw₀.1 q, fun x => hw₀.2 (l' x)⟩
  have h_step_50247 : aux_sym_311 s (aux_sym_6637 w₀ l') a b := by
    intro n x hx e
    have h1 := h_step_51927 n x (fun q => by rw [← hla]; exact hx q) e
    show w₀ (l' (∑ i, a (x i) * b (e i))) = Finset.univ.sup fun i => w₀ (l' (b (e i)))
    simp only [map_sum, map_mul, hla, hlb]
    exact h1
  have h_step_43638 : aux_sym_6637 w₀ l' = w := h_step_54226 F F Φ a b s w hw g (aux_sym_6637 w₀ l') hw' hab ⟨aux_sym_3156, h_step_31216⟩ h_step_31574 h_step_50247
    (Valuation.ext fun x => by show w₀ (l' (a x)) = w (a x); rw [hla]; exact h_step_54116 x)
    (Valuation.ext fun x => by show w₀ (l' (b x)) = w (b x); rw [hlb]; exact hl' (b x))
  have h_step_28217 : ∀ y, w₀ (l' y) = w y := fun y => DFunLike.congr_fun h_step_43638 y
  obtain ⟨hfr, -⟩ := h_step_41516 F F Φ a b s w hw g hab ⟨aux_sym_3156, h_step_31216⟩ h_step_31574
  have hgen : ∀ y ∈ Subring.closure ((a : F → Φ) '' {x | w (a x) ≤ 1} ∪ (b : F → Φ) '' {x | w (b x) ≤ 1}),
      w y ≤ 1 ∧ aux_decl_974 w₀ (l' y) = ι (aux_decl_974 w y) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hx, by rw [hla]; exact h_step_6274 x hx⟩
      · exact ⟨hx, by rw [hlb, h_step_25460]⟩
    | zero => exact ⟨by simp, by rw [map_zero, aux_eq_zero_lem_1071 w₀, aux_eq_zero_lem_1071 w, map_zero]⟩
    | one => exact ⟨by simp, by rw [map_one, aux_eq_lem_7411 w₀, aux_eq_lem_7411 w, map_one]⟩
    | add y z _ _ hy hz =>
      exact ⟨(w.map_add y z).trans (max_le hy.1 hz.1), by
        rw [map_add, aux_eq_lem_8275 w₀ ((h_step_28217 y).trans_le hy.1) ((h_step_28217 z).trans_le hz.1), aux_eq_lem_8275 w hy.1 hz.1,
          map_add, hy.2, hz.2]⟩
    | neg y _ hy =>
      exact ⟨by rw [Valuation.map_neg]; exact hy.1, by
        rw [map_neg, aux_eq_lem_6373 w₀ ((h_step_28217 y).trans_le hy.1), aux_eq_lem_6373 w hy.1, map_neg, hy.2]⟩
    | mul y z _ _ hy hz =>
      exact ⟨(w.map_mul y z).trans_le (mul_le_one' hy.1 hz.1), by
        rw [map_mul, aux_eq_lem_5377 w₀ ((h_step_28217 y).trans_le hy.1) ((h_step_28217 z).trans_le hz.1), aux_eq_lem_5377 w hy.1 hz.1,
          map_mul, hy.2, hz.2]⟩
  have hint : ∀ y, w y ≤ 1 → aux_decl_974 w₀ (l' y) = ι (aux_decl_974 w y) := by
    intro y hy
    obtain ⟨n, hn, d, hd, aux_sym_1538, h_step_33282⟩ := hfr y (Set.mem_univ y) hy
    have hn' := hgen n hn
    have hd' := hgen d hd
    have h_step_55943 : ι (aux_decl_974 w d) ≠ 0 := by
      rw [Ne, map_eq_zero_iff ι ι.injective, aux_lem_28963 w hd'.1, aux_sym_1538]
      exact lt_irrefl 1
    have h1 : aux_decl_974 w₀ (l' y) * ι (aux_decl_974 w d) = ι (aux_decl_974 w y) * ι (aux_decl_974 w d) := by
      calc aux_decl_974 w₀ (l' y) * ι (aux_decl_974 w d) = aux_decl_974 w₀ (l' y) * aux_decl_974 w₀ (l' d) := by rw [hd'.2]
        _ = aux_decl_974 w₀ (l' (y * d)) := by
          rw [map_mul, aux_eq_lem_5377 w₀ ((h_step_28217 y).trans_le hy) ((h_step_28217 d).trans_le hd'.1)]
        _ = ι (aux_decl_974 w (y * d)) := by rw [h_step_33282]; exact hn'.2
        _ = ι (aux_decl_974 w y) * ι (aux_decl_974 w d) := by rw [aux_eq_lem_5377 w hy hd'.1, map_mul]
    exact mul_right_cancel₀ h_step_55943 h1
  have hcong : ∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1 := fun f hf => by
    rw [← aux_iff_lem_135 w₀ ((h_step_28217 _).trans_le hf) ((hl' _).trans_le hf), hint _ hf, h_step_49299 _ (h_step_21914 f hf)]
  refine ⟨Ω, inferInstance, inferInstance, w₀, l, l', hw₀, hl, h_step_43638, h_step_19026, hcong, aux_sym_3156 i, ?_⟩
  refine (aux_lem_23158 F Ω ((l.comp a : F →ₐ[aux_sym_7787] Ω) : F →+* Ω) w₀ 1 ![l' (a (aux_sym_3156 i))]
    (fun j => by rw [Subsingleton.elim j 0]; exact (h_step_28217 _).trans_le (h_step_47651 i))).mpr ?_
  refine algebraicIndependent_unique_type_iff.mpr ?_
  show Transcendental _ (aux_decl_974 w₀ (l' (a (aux_sym_3156 i))))
  rw [hint _ (h_step_47651 i), h_step_3491]
  exact fun h => h_step_7625 (aux_lem_8113
    (Subfield.closure_mono (Set.image_mono (by rintro y ⟨⟨x, hx⟩, hy⟩; exact ⟨⟨a x, hx⟩, hy⟩))) h)

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6310

namespace aux_sym_5167.aux_sym_6953.AuxNs4104

public theorem aux_lem_8067 : auxDef_2121 := AuxNs6310.aux_lem_20674 AuxNs6310.aux_lem_24843

end aux_sym_5167.aux_sym_6953.AuxNs4104
