import Proofs.ZMod.ZmodPrimeFinset3

noncomputable section

namespace aux_sym_4781.AuxNs2484
open aux_sym_4249 aux_sym_5167
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open scoped NNReal

variable {T : aux_sym_5167.AuxNs4834} {s : AuxStruct286} {m : ℕ}

private theorem aux_le_lem_198 (h : AuxNs756 T s m) : (1 : ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.fld_151.card.2.2.trans_le h.aux_sym_5500)

private theorem aux_le_lem_5318 (h : AuxNs756 T s m) {x : ℝ} (h₁ : -(m : ℝ) ≤ x)
    (h₂ : x ≤ (m : ℝ) ^ 3 + m) : |x| ≤ 2 * (m : ℝ) ^ 3 := by
  have hm := aux_le_lem_198 h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem aux_le_lem_1538 (h : AuxNs756 T s m) : 1 ≤ (m : ℝ) ^ 3 :=
  one_le_pow₀ (aux_le_lem_198 h)

private theorem aux_eq_lem_14880 (h : T.AuxNs406) (l : T.ι) : ∃ β : G.aux_sym_788 T.dep, G.aux_sym_788.aux_sym_73 β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

private theorem le_of_finset_lem_138 (h : T.AuxNs406) (U : Finset T.ι) : G.aux_sym_5 T.dep U ≤ T.k ^ 2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (G.aux_sym_788 T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1

private theorem aux_lem_11552 (h : AuxNs756 T s m) {a : AuxNs1992 T} (hy : a.y = 0)
    (hle : ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (h_step_6520 : ∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β)
    (h_step_29544 : |a.β| ≤ 2 * (m : ℝ) ^ 3) : AuxNs1992.AuxNs331 T m a :=
  ⟨hle, h_step_6520, h_step_29544, fun _ => hy ▸ h.fld_151.zero⟩

private theorem nnreal_le_lem_16 (β β' : G.aux_sym_788 T.dep) :
    (Pi.single β (1 : ℝ≥0) : G.aux_sym_788 T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | aux_sym_8036 <;> simp [*]

private theorem aux_lem_4913 (h : AuxNs756 T s m) (β : G.aux_sym_788 T.dep) {α : ℝ}
    (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    AuxNs1992.AuxNs331 T m (G.AuxStruct286.aux_sym_10069 T.dep β α) ∧ AuxNs1992.AuxNs177 T (G.AuxStruct286.aux_sym_10069 T.dep β α) :=
  ⟨aux_lem_11552 h rfl (fun β' => ⟨nnreal_le_lem_16 β β', nnreal_le_lem_16 β β'⟩)
    ⟨β, .inl (by simp [G.AuxStruct286.aux_sym_10069])⟩ hα, rfl, le_rfl⟩

private theorem aux_lem_31722 (h : AuxNs756 T s m) (β : G.aux_sym_788 T.dep) :
    AuxNs1992.AuxNs331 T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      AuxNs1992.AuxNs177 T (⟨0, 0, Pi.single β 1, 0⟩ : AuxNs1992 T) :=
  ⟨aux_lem_11552 h rfl (fun β' => ⟨zero_le_one, nnreal_le_lem_16 β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩

private theorem of_nnreal_lem_434 (h : AuxNs756 T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1)
    (h_step_6520 : ∃ l, 1 / 2 ≤ ω l) (h_step_41139 : 0 ≤ γ) (hγ : γ ≤ m) :
    AuxNs1992.AuxNs331 T m (G.AuxStruct286.aux_sym_23 T.dep s ω γ) ∧
      AuxNs1992.AuxNs177 T (G.AuxStruct286.aux_sym_23 T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := h_step_6520
  obtain ⟨β, rfl⟩ := aux_eq_lem_14880 h.fld_151 l
  refine ⟨aux_lem_11552 h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have : γ * s.N ≤ γ := mul_le_of_le_one_right h_step_41139 h.aux_sym_9794
  have := aux_le_lem_1538 h
  exact aux_le_lem_5318 h (x := γ * s.N) (by nlinarith [s.aux_sym_2120]) (by linarith)

private theorem of_finset_lem_234 (h : AuxNs756 T s m) {y : auxDef_2091 T} {U : Finset T.ι} {θ : ℝ}
    (hU : U.Nonempty) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ m) (hy : y.2 = false → y.1 ∈ T.small) :
    AuxNs1992.AuxNs331 T m (G.AuxStruct286.aux_sym_3679 T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := aux_eq_lem_14880 h.fld_151 l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [G.AuxStruct286.aux_sym_3679]
    split_ifs <;> simp
  · simp [G.AuxStruct286.aux_sym_3679, hl]
  have hnb : (G.aux_sym_5 T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (le_of_finset_lem_138 h.fld_151 U).trans (Nat.pow_le_pow_left h.aux_sym_5500 2)
  have hA : (G.aux_sym_5 T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m :=
    mul_le_mul hnb h.aux_sym_4136 s.aux_sym_8143.le (sq_nonneg _)
  have : θ * s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.aux_sym_9794
  have := mul_nonneg (Nat.cast_nonneg (G.aux_sym_5 T.dep U)) s.aux_sym_8143.le
  have := mul_nonneg hθ₀ s.aux_sym_2120.le
  exact aux_le_lem_5318 h (by simp only [G.AuxStruct286.aux_sym_3679]; linarith)
    (by simp only [G.AuxStruct286.aux_sym_3679]; nlinarith)

private theorem aux_lem_26287 (h : AuxNs756 T s m) :
    (G.AuxStruct286.M T.dep s : aux_sym_7815 (AuxNs1992 T)).AuxNs366
      (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.AuxNs177 T a) := by
  have := aux_le_lem_1538 h
  have hβ (β : G.aux_sym_788 T.dep) : (G.AuxStruct286.aux_sym_1920 T.dep s β : aux_sym_7815 (AuxNs1992 T)).AuxNs366
      (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.AuxNs177 T a) :=
    ⟨aux_lem_4913 h β (aux_le_lem_5318 h (by linarith [s.aux_sym_8143])
      (by linarith [h.aux_sym_4136])), aux_lem_31722 h β⟩
  obtain ⟨l⟩ := h.fld_151.ne
  obtain ⟨β₀, -⟩ := aux_eq_lem_14880 h.fld_151 l
  unfold G.AuxStruct286.M
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact (aux_sym_7815.iff_of_list_lem_6 ..).2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩

private theorem aux_lem_29397 (h : AuxNs756 T s m) :
    (G.AuxStruct286.AuxStruct4 T.dep s : aux_sym_7815 (AuxNs1992 T)).AuxNs366
      (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.AuxNs177 T a) := by
  have hm := aux_le_lem_198 h
  obtain ⟨l⟩ := h.fld_151.ne
  have : s.ε * s.N ≤ 1 := by nlinarith [h.aux_sym_4997, h.aux_sym_9794, s.ε_pos, s.aux_sym_2120]
  have := aux_le_lem_1538 h
  refine ⟨aux_lem_26287 h, (aux_sym_7815.aux_lem_4021 ..).2 ⟨of_nnreal_lem_434 h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => aux_lem_4913 h β ?_⟩⟩
  exact aux_le_lem_5318 h (by nlinarith [s.aux_sym_8143, s.ε_pos, s.aux_sym_2120])
    (by linarith [h.aux_sym_4136])

theorem aux_lem_10883 (h : AuxNs756 T s m) :
    (G.AuxStruct286.M T.dep s : aux_sym_7815 (AuxNs1992 T)).AuxNs366
        (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.AuxNs177 T a) ∧
      (G.AuxStruct286.AuxStruct4 T.dep s : aux_sym_7815 (AuxNs1992 T)).AuxNs366
        (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.AuxNs177 T a) :=
  ⟨aux_lem_26287 h, aux_lem_29397 h⟩

theorem aux_lem_24078 : auxDef_2634 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.aux_sym_5500
  have hfix (a : AuxNs1992 T) (ha : AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.AuxNs177 T a) :
      AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := (aux_lem_26287 h).mono hfix
  have hO := (aux_lem_29397 h).mono hfix
  refine aux_sym_7815.AuxNs366.aux_decl_5 (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, of_finset_lem_234 h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | c ω γ =>
    obtain ⟨⟨hω, h_step_6520, h_step_41139, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (of_nnreal_lem_434 h hω h_step_6520 h_step_41139 (hγ.trans hk))⟩, hO⟩

theorem aux_lem_7430 : finsetDef_236 := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a : AuxNs1992 T) (ha : AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.AuxNs177 T a) :
      AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨(aux_lem_26287 h).mono hfix, of_finset_lem_234 h hU hθ₀ (hθ.trans (by exact_mod_cast h.aux_sym_5500))
    nofun, .inl rfl⟩, (aux_lem_29397 h).mono hfix⟩

end aux_sym_4781.AuxNs2484
