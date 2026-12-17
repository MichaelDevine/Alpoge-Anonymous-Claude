import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixFinrankLinearMap

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix AuxNs3983

namespace AuxNs4722

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {Y : AuxNs3983 g' k' Γ}
  {φ : Hom Y X}

theorem of_complex_lem_311 (hφ : φ.AuxNs437) {q : ℕ} {F : V (Fin g) → ℂ}
    (hF : AuxNs3529 X.Ω X.lattice q F) : AuxNs3529 Y.Ω Y.lattice q (F ∘ φ.real) := by
  obtain ⟨N, hN⟩ := φ.linear
  refine ⟨?_, fun l hl => funext fun a => ?_⟩
  · have h := aux_sym_8435.aux_decl_100 Y.aux_sym_5808 (α := Unit) (W := fun _ => X.Ω) (fun _ => X.aux_sym_5808) (l := fun _ => (q : ℝ))
      (G := fun _ => F) (fun _ => hF.1) (fun _ => φ.real) (fun _ => N) (fun _ a => hN a) (k := (q : ℝ))
      (fun a b => by simp [hφ.isometry a b])
    convert h using 1
    funext a
    simp
  · have e := congrFun (hF.2 _ (φ.lattice l hl)) (φ.real a)
    simp only [aux_sym_79, Function.comp_apply, map_add] at e ⊢
    rw [← hφ.isometry (aux_sym_152 l) a, φ.fld_2614]
    exact e

theorem aux_lem_22577 {σ : Γ} {n : ℕ} {a a' : aux_sym_9092 (Fin g')} (h : AuxNs3684 (Y.action σ) n a a') :
    AuxNs3684 (X.action σ) n (φ.aux_sym_1762 a) (φ.aux_sym_1762 a') := by
  unfold AuxNs3684
  rw [← map_smul, ← map_smul]
  exact φ.action σ _ _ h

theorem of_complex_lem_838 {σ : Γ} {F F' : V (Fin g) → ℂ} (h : AuxNs2310 σ.1 (X.action σ) F F') :
    AuxNs2310 σ.1 (Y.action σ) (F ∘ φ.real) (F' ∘ φ.real) := by
  intro a
  obtain ⟨n, n₀, hn⟩ := h (φ.aux_sym_1762 a)
  refine ⟨n, n₀, fun a' m => ?_⟩
  simp only [Function.comp_apply, φ.fld_2614]
  exact hn _ (aux_lem_22577 m)

theorem aux_lem_30613 (hφ : φ.AuxNs437) {σ : Γ} {b b' : V (Fin g')} (h : Y.auxDef_8468 σ b b') :
    X.auxDef_8468 σ (φ.real b) (φ.real b') := by
  intro r r₀ hr
  obtain ⟨κ, aux_sym_6518, hκ⟩ := h r r₀ hr
  exact ⟨κ, aux_sym_6518, fun F F' hF hF' c =>
    hκ _ _ (of_complex_lem_311 hφ hF) (of_complex_lem_311 hφ hF') (of_complex_lem_838 c)⟩

private theorem aux_eq_lem_3061 (x : V (Fin g')) (i : Fin g') :
    sym (aux_sym_152 ((Pi.single i 1, 0) : aux_sym_9092 (Fin g'))) x = x.2 i := by
  simp [sym, aux_sym_152, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

private theorem aux_eq_lem_4271 (x : V (Fin g')) (i : Fin g') :
    sym (aux_sym_152 ((0, Pi.single i 1) : aux_sym_9092 (Fin g'))) x = -x.1 i := by
  simp [sym, aux_sym_152, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

theorem aux_mem_lem_197 (hφ : φ.AuxNs437) {x : V (Fin g')} (h : φ.real x ∈ X.auxDef_170) :
    x ∈ Y.auxDef_170 := by
  obtain ⟨l, hl, e⟩ := (AuxNs3983.aux_iff_lem_123 (X := X)).1 h
  have key (a : aux_sym_9092 (Fin g')) : sym (aux_sym_152 a) x = aux_sym_4960 (φ.aux_sym_1762 a) l := by
    rw [← hφ.isometry, φ.fld_2614, ← e, aux_sym_6777]
  obtain ⟨m, hm⟩ : ∃ m : aux_sym_9092 (Fin g'), aux_sym_152 m = x := by
    refine ⟨(fun i => -aux_sym_4960 (φ.aux_sym_1762 (0, Pi.single i 1)) l, fun i => aux_sym_4960 (φ.aux_sym_1762 (Pi.single i 1, 0)) l), ?_⟩
    ext i
    · simp only [aux_sym_152, Rat.cast_neg]
      rw [← key, aux_eq_lem_4271, neg_neg]
    · simp only [aux_sym_152]
      rw [← key, aux_eq_lem_3061]
  refine (AuxNs3983.aux_iff_lem_123 (X := Y)).2 ⟨m, hφ.reflects m ?_, hm⟩
  have : aux_sym_152 (φ.aux_sym_1762 m) = aux_sym_152 l := by rw [← φ.fld_2614, hm, e]
  rw [aux_injective_lem_113 this]
  exact hl

theorem aux_iff_lem_579 (ex : AuxNs648) (un : AuxNs3325) (hφ : φ.AuxNs437) {b : V (Fin g')} :
    X.AuxNs5938 (φ.real b) ↔ Y.AuxNs5938 b := by
  refine ⟨fun h σ => ?_, fun h σ => aux_lem_30613 hφ (h σ)⟩
  obtain ⟨b', hb'⟩ := ex _ _ _ Y σ b
  have hX : φ.real b - φ.real b' ∈ X.auxDef_170 :=
    ((un _ _ _ X σ).1 _ _ _ _ (aux_lem_30613 hφ hb') (by rw [sub_self]; exact zero_mem _)).1 (h σ)
  have hY : b - b' ∈ Y.auxDef_170 := aux_mem_lem_197 hφ (by rwa [map_sub])
  exact ((un _ _ _ Y σ).1 _ _ _ _ hb' (by rw [sub_self]; exact zero_mem _)).2 hY

theorem of_complex_lem_717 (hφ : φ.AuxNs437) {r : ℕ} {ι : Type} {F : ι → V (Fin g) → ℂ}
    (h : X.AuxNs5205 r F) : Y.AuxNs5205 r fun l => F l ∘ φ.real := by
  obtain ⟨r₀, aux_sym_5656, form, H, hH, aux_sym_10934⟩ := h
  refine ⟨r₀, aux_sym_5656, fun l => of_complex_lem_311 hφ (form l), ⟨H, hH, fun σ hσ => ?_⟩⟩
  obtain ⟨d, d₀, hd⟩ := aux_sym_10934 σ hσ
  exact ⟨d, d₀, fun l => of_complex_lem_838 (hd l)⟩

theorem iff_of_complex_lem_68 {ι : Type} {F : ι → V (Fin g) → ℂ} {b : V (Fin g')} {η : ℝ} :
    numberFieldFinrankRingHomDef_26 (fun l => F l ∘ φ.real) b η ↔ numberFieldFinrankRingHomDef_26 F (φ.real b) η := by
  simp only [numberFieldFinrankRingHomDef_26, Function.comp_apply, map_nsmul]

theorem aux_iff_lem_1699 (aux_sym_4565 : AuxNs6624) (aux_sym_5652 : AuxNs2969) (hφ : φ.AuxNs437) (i₀ : Γ.index ≠ 0)
    {b : V (Fin g')} (hb : Y.AuxNs5938 b) (η : ℝ) : X.AuxNs6367 (φ.real b) η ↔ Y.AuxNs6367 b η := by
  refine ⟨fun h => ?_, fun h => ⟨h.1, fun r ι _ F hF => iff_of_complex_lem_68.1 (h.2 r ι _ (of_complex_lem_717 hφ hF))⟩⟩
  obtain ⟨rat, zero, -⟩ := aux_sym_4565 _ _ _ X 2 two_ne_zero even_two
  refine (aux_sym_5652 _ _ _ Y b η hb).1 2 (aux_sym_6119 (Fin g) 2) (fun l => matrixComplexDef_182 2 X.Ω l ∘ φ.real) i₀
    (of_complex_lem_717 hφ rat) (fun x => zero (φ.real x)) ?_
  exact iff_of_complex_lem_68.2 (h.2 2 _ _ rat)

end AuxNs4722

theorem aux_sym_555 : AuxNs648 → AuxNs3325 → AuxNs6624 → AuxNs2969 → AuxNs4722 := by
  intro ex un aux_sym_4565 aux_sym_5652 g k Γ X g' k' Y φ b hφ
  exact ⟨AuxNs4722.aux_iff_lem_579 ex un hφ, fun i₀ hb η => AuxNs4722.aux_iff_lem_1699 aux_sym_4565 aux_sym_5652 hφ i₀ hb η⟩

end AuxNs4304.AuxNs98
