import Proofs.Finset.FinsetListOption

noncomputable section
namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open scoped NNReal

namespace NnrealFinsetNs11

variable {T : aux_sym_5167.AuxNs4834} {s : AuxStruct286} {m : ℕ}

theorem nnreal_le_lem_71 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem nnreal_le_lem_16 (β β' : G.aux_sym_788 T.dep) : (Pi.single β (1 : ℝ≥0) : G.aux_sym_788 T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | aux_sym_8036
  · simp
  · simp [aux_sym_8036]

theorem aux_lem_17258 (h : T.AuxNs406) (l : T.ι) : ∃ β : G.aux_sym_788 T.dep, G.aux_sym_788.aux_sym_73 β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

theorem card_le_lem_239 (h : T.AuxNs406) : Fintype.card (G.aux_sym_788 T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.aux_sym_788 T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.aux_sym_788 T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)

theorem aux_sym_3424 (h : T.AuxNs406) (U : Finset T.ι) : G.aux_sym_5 T.dep U ≤ T.k ^ 2 := by
  unfold G.aux_sym_5
  exact (Finset.card_le_univ _).trans (card_le_lem_239 h)

theorem aux_sym_95 (h : AuxNs327 T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this

theorem aux_le_lem_8446 (h : AuxNs327 T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := aux_sym_95 h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]

theorem aux_le_lem_6102 (h : AuxNs327 T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := aux_sym_95 h
  have h3 := aux_le_lem_8446 h
  have hA := h.A
  have h_step_37854 := s.aux_sym_8143
  rw [abs_le]; constructor <;> linarith

theorem aux_le_lem_6162 (h : AuxNs327 T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := aux_sym_95 h
  have h3 := aux_le_lem_8446 h
  have hA := h.A
  have h_step_37854 := s.aux_sym_8143
  have h_step_7112 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.aux_sym_2120.le
  have hN := h.N
  have h_step_52230 : 0 < s.ε * s.N := mul_pos s.ε_pos s.aux_sym_2120
  rw [abs_le]; constructor <;> linarith

theorem aux_le_lem_6185 (h : AuxNs327 T s m) {γ : ℝ} (h_step_29846 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := aux_sym_95 h
  have h3 := aux_le_lem_8446 h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right h_step_29846 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg h_step_29846 s.aux_sym_2120.le
  rw [abs_le]; constructor <;> linarith

theorem le_of_finset_lem_6 (h : AuxNs327 T s m) (U : Finset T.ι) {θ : ℝ} (h_step_54337 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.aux_sym_5 T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := aux_sym_95 h
  have h3 := aux_le_lem_8446 h
  have hnb : (G.aux_sym_5 T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.aux_sym_5 T.dep U ≤ m ^ 2 := (aux_sym_3424 h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have h_step_37854 := s.aux_sym_8143
  have h_step_44529 : (G.aux_sym_5 T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA h_step_37854.le (sq_nonneg _)
  have h_step_32201 : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have h_step_11625 : 0 ≤ (G.aux_sym_5 T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) h_step_37854.le
  have h_step_26345 : θ * s.N ≤ θ := mul_le_of_le_one_right h_step_54337 h.N
  have h_step_22863 : 0 ≤ θ * s.N := mul_nonneg h_step_54337 s.aux_sym_2120.le
  rw [abs_le]; constructor <;> linarith

theorem aux_lem_20004 (h : AuxNs327 T s m) (β : G.aux_sym_788 T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    aux_sym_6738.AuxNs149 T m (G.AuxStruct286.aux_sym_10069 (V := aux_sym_3628 T) T.dep β α) ∧ aux_sym_6738.AuxNs177 T (G.AuxStruct286.aux_sym_10069 (V := aux_sym_3628 T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold aux_sym_6738.AuxNs149
  refine ⟨fun β' => ⟨nnreal_le_lem_16 β β', nnreal_le_lem_16 β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.aux_sym_788 T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact nnreal_le_lem_71

theorem aux_lem_22808 (h : AuxNs327 T s m) (β : G.aux_sym_788 T.dep) :
    aux_sym_6738.AuxNs149 T m (⟨0, 0, Pi.single β 1, 0⟩ : aux_sym_6738 T) ∧ aux_sym_6738.AuxNs177 T (⟨0, 0, Pi.single β 1, 0⟩ : aux_sym_6738 T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold aux_sym_6738.AuxNs149
  refine ⟨fun β' => ⟨zero_le_one, nnreal_le_lem_16 β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.aux_sym_788 T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact nnreal_le_lem_71
  · have := aux_le_lem_8446 h
    have := aux_sym_95 h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity

theorem of_nnreal_lem_24 (h : AuxNs327 T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (h_step_22505 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    aux_sym_6738.AuxNs149 T m (G.AuxStruct286.aux_sym_23 (V := aux_sym_3628 T) T.dep s ω γ) ∧ aux_sym_6738.AuxNs177 T (G.AuxStruct286.aux_sym_23 (V := aux_sym_3628 T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold aux_sym_6738.AuxNs149
  obtain ⟨l, hl⟩ := h_step_22505
  obtain ⟨β, hβ⟩ := aux_lem_17258 h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.aux_sym_788.aux_sym_73 β)
  rw [hβ]
  exact hl

theorem of_finset_lem_13 (h : AuxNs327 T s m) {y : aux_sym_3628 T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (h_step_54337 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    aux_sym_6738.AuxNs149 T m (G.AuxStruct286.aux_sym_3679 (V := aux_sym_3628 T) T.dep s y U θ) := by
  unfold aux_sym_6738.AuxNs149
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := aux_lem_17258 h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, le_of_finset_lem_6 h U h_step_54337 (hθ.trans hk), hy⟩
  · show (if G.aux_sym_788.aux_sym_73 β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.aux_sym_788.aux_sym_73 β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact nnreal_le_lem_71

theorem aux_lem_33341 (h : AuxNs327 T s m) :
    (G.AuxStruct286.M (V := aux_sym_3628 T) T.dep s).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.AuxNs177 T a) := by
  have h_step_14885 : ∀ β, (G.AuxStruct286.aux_sym_1920 (V := aux_sym_3628 T) T.dep s β).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.AuxNs177 T a) :=
    fun β => ⟨aux_lem_20004 h β (aux_le_lem_6102 h), aux_lem_22808 h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := aux_lem_17258 h.wf l
  have aux_sym_8036 : (Finset.univ : Finset (G.aux_sym_788 T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.AuxStruct286.M
  split
  · rename_i he
    exact absurd he aux_sym_8036
  · exact (aux_sym_7815.iff_of_list_lem_6 ..).2 ⟨h_step_14885 _, List.forall_mem_map.2 fun β _ => h_step_14885 β⟩

theorem aux_lem_16061 (h : AuxNs327 T s m) :
    (G.AuxStruct286.AuxStruct4 (V := aux_sym_3628 T) T.dep s).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.AuxNs177 T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨aux_lem_33341 h, (aux_sym_7815.aux_lem_4021 ..).2 ⟨of_nnreal_lem_24 h (fun _ => le_rfl) ⟨l, nnreal_le_lem_71⟩
    (aux_le_lem_6185 h zero_le_one (aux_sym_95 h)), List.forall_mem_map.2 fun β _ => aux_lem_20004 h β (aux_le_lem_6162 h)⟩⟩

end NnrealFinsetNs11

open NnrealFinsetNs11

theorem aux_lem_21708 : auxDef_8142 := fun _ _ _ h => ⟨aux_lem_33341 h, aux_lem_16061 h⟩

theorem aux_lem_1814 : auxDef_3281 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : aux_sym_6738 T, aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.AuxNs177 T a → aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine aux_sym_7815.AuxNs366.aux_decl_5 (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have h_step_30142 : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨aux_sym_7815.AuxNs366.mono hfix (aux_lem_33341 h), ⟨of_finset_lem_13 h h_step_30142.1.1 h_step_30142.1.2.1 h_step_30142.1.2.2 (fun _ => h_step_30142.2), rfl⟩⟩,
      aux_sym_7815.AuxNs366.mono hfix (aux_lem_16061 h)⟩
  | c ω γ =>
    have h_step_30142 : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨aux_sym_7815.AuxNs366.mono hfix (aux_lem_33341 h), hfix _ (of_nnreal_lem_24 h h_step_30142.1 h_step_30142.2.1
      (aux_le_lem_6185 h h_step_30142.2.2.1 (h_step_30142.2.2.2.trans hk)))⟩, aux_sym_7815.AuxNs366.mono hfix (aux_lem_16061 h)⟩

theorem aux_lem_1042 : finsetDef_297 := by
  intro T s m h z U θ h_step_6258
  have h_step_28227 : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := h_step_6258
  have hfix : ∀ a : aux_sym_6738 T, aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.AuxNs177 T a → aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨aux_sym_7815.AuxNs366.mono hfix (aux_lem_33341 h),
    ⟨of_finset_lem_13 h h_step_28227.1 h_step_28227.2.1 h_step_28227.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, aux_sym_7815.AuxNs366.mono hfix (aux_lem_16061 h)⟩

end aux_sym_5167.E.AuxNs3967
