module
public import Proofs.Galois.GaloisNumberFieldAlgHom38
public import Proofs.Measure.MeasureGaloisNumberFieldLe358
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.NumberField.NumberFieldZmodFinset

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : aux_sym_6503} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem aux_sym_4539 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).aux_sym_181 = 0) : (aux_sym_4518 s u).aux_sym_181 = 0 := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).aux_sym_181 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).aux_sym_181 = 0
      rw [← aux_sym_10020.nnreal_eq_zero_lem_2 (0 : w.W.M.F), aux_sym_6440.aux_sym_1080]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [aux_sym_6440.aux_eq_lem_2289, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem alg_hom_card_eq_lem (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.finrank_card_eq_lem]
  rw [← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem finset_lem_11 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {sc : AuxStruct286} (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065)
    (C : AuxNs423 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : aux_sym_360 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (aux_sym_6957 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.aux_sym_10933 k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ k, aux_sym_1797 → aux_sym_8728 w.D (G.aux_sym_10933 k)) (aux_sym_5944 : ∀ k < G.n, AuxNs2909 (Z k)) (V : Fin G.n → aux_sym_1797 → 𝓞 L)
    (hV : ∀ k : Fin G.n, V k = w.algHomDef_175 1 (Z k)) :
    w.AuxNs6522 sc (fun i : Fin G.n × (L ≃ₐ[ℚ] L) => (C.S (G.n - i.1) i.2).aux_sym_3831) V
      (aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 => (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y (Z h_step_11866.1)) := by
  classical
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((aux_sym_6957 (G.n - 0) 0 1).names (Z 0) (aux_sym_5944 0 hnpos))
  have aux_sym_6653 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have h_step_35019 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).aux_sym_3831
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun h_step_11866 => (if h : h_step_11866.1 < G.n then ⟨h_step_11866.1, h⟩ else ⟨0, hnpos⟩, h_step_11866.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω (e i).2 (G.aux_sym_10933 i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => aux_sym_6957 (G.n - ((e i).1 : ℕ)) i.1 i.2
  have aux_sym_2202 : (aux_sym_4518 s fun i => (J i).Y (Z i.1)) =
      aux_sym_4518 s fun h_step_11866 => (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y (Z h_step_11866.1) := by
    refine aux_eq_lem_11186 fun i hi => ?_
    obtain ⟨k, τ'⟩ := i
    show (aux_sym_6957 (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (Z k) = _
    rw [he k (hmem _ hi) τ']
  have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
    rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
    rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
    rw [hij.1, hij.2]
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
    rintro ⟨k, τ'⟩ hα
    refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
    rw [he k k.2]
  have ha : ∀ α, AuxNs5949 sc.n (a α) := fun α => C.of_alg_hom_lem_14 _ _
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, alg_hom_card_eq_lem w]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_lem_2.ne')
  have hZ' : ∀ i ∈ s, AuxNs2909 (Z i.1) := fun i hi => aux_sym_5944 i.1 (hmem i hi)
  have hV' : ∀ i ∈ s, V (e i).1 = w.algHomDef_175 1 (Z i.1) := by
    rintro ⟨k, τ'⟩ hi
    rw [he k (hmem _ hi)]
    exact hV ⟨k, hmem _ hi⟩
  have h_step_7273 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.fld_2645]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [h_step_7273, h_step_35019, aux_sym_6653]
  have h4 : 50 * w.aux_sym_9065 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.fld_440]
  have key := w.of_exp_log_lem_4 (sc := sc) (q := fun i => G.aux_sym_10933 i.1) s hcard hN1 e hinj a ha0 ha J
    hF.aux_sym_7415.2.2.1.2.1 hε₀ (fun i => Z i.1) hZ' V hV' hF.fld_2091 h1 h2 hF.fld_5 hF.log_fld_12 h3 h4
  rw [aux_sym_2202] at key
  exact key

theorem dist_finset_le_lem_11 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {sc : AuxStruct286} (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065)
    (C : AuxNs423 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : aux_sym_360 L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (hnpos : 0 < G.n)
    (aux_sym_6957 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.aux_sym_10933 k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀)
    (γ γ₀ : auxDef_4947)
    (hγ : ∀ k < G.n, aux_decl_574 γ (G.X k) = w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * w.algHomDef_175 1 G.R o)
    (h_step_41139 : ∀ k < G.n, aux_sym_297 (fun o => w.algHomDef_175 1 (aux_decl_574 γ₀ (w.auxDef_6287 1 (G.X k) fun o => G.finsetDef_11 k * w.algHomDef_175 1 G.R o)) o ≠
      G.small (w.algHomDef_175 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) :
    dist (aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 => (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y (aux_decl_574 γ₀ (aux_decl_574 γ (G.X h_step_11866.1))))
      (aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 =>
        (aux_sym_6957 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 h_step_11866.1) (G.small (G.aux_sym_6888 1) h_step_11866.1 o)) ≤
      20 * sc.e := by
  classical
  have hω : w.AuxStruct101 sc.ω := hF.aux_sym_7415.2.2.1.2.1
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_2
  have aux_sym_10160 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans w.card_le_lem_138
  have hc : w.aux_sym_9065 ≤ sc.T := by
    have h_step_42554 : w.aux_sym_9065 ^ 10 ≤ sc.T := hF.aux_sym_7415.2.2.2
    have : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 10 := le_self_pow₀ aux_sym_10160 (by norm_num)
    linarith
  have h_step_19147 : G.aux_sym_6888 1 = w.algHomDef_175 1 G.R := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have aux_sym_10342 := finset_lem_11 w G C hF hnpos aux_sym_6957 (fun k => aux_decl_574 γ₀ (aux_decl_574 γ (G.X k)))
    (fun k hk => ((G.aux_lem_17867 hk).aux_decl_574 γ).aux_decl_574 γ₀) (fun α => w.algHomDef_175 1 (aux_decl_574 γ₀ (aux_decl_574 γ (G.X α)))) (fun α => rfl)
  have aux_sym_7983 := finset_lem_11 w G C hF hnpos aux_sym_6957 (fun k o => zmodDef_268 (w.aux_decl_33 1) (G.aux_sym_10933 k) (G.small (G.aux_sym_6888 1) k o))
    (fun k hk => G.aux_lem_4717 (Or.inr rfl) hk) (fun α => G.small (G.aux_sym_6888 1) α)
    (fun α => (G.aux_eq_lem_9434 (Or.inr rfl) α.2).symm)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have h_step_4407 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.fld_1346
  have hτ1 : sc.τ ≤ 1 := by
    have hT : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
    have h_step_14050 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT]
      have : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.aux_sym_5686]
      linarith [sc.aux_sym_5686]
    exact sc.fld_2523.trans (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le hT.le) h_step_14050)
  refine aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6522.aux_le_lem_87 w aux_sym_10342 aux_sym_7983 hω hc (fun α => ?_) (fun P hP => ?_)
  · have h := h_step_41139 α α.2
    rw [← hγ α α.2, ← h_step_19147] at h
    refine h.trans ?_
    rw [div_le_iff₀ hu]
    nlinarith
  · have h_step_32314 : P ∈ w.aux_sym_5458 := hω hP
    have hQR : (0 : ℝ) < (G.aux_sym_447 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.aux_sym_447)
    have h_step_27067 : (G.aux_sym_447 : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.fld_2301
      have h4 : (1 : ℝ) ≤ w.aux_sym_9065 ^ 4 * G.aux_sym_2665 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_10160) G.fld_2980
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.aux_sym_447 : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.aux_sym_1041 P hP
    have h_step_43576 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.aux_sym_447 : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.aux_sym_447 : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.aux_sym_447 : ℝ)) := by ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.aux_sym_447 : ℝ) := by positivity
      have aux_sym_1930 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      nlinarith
    have h_step_55255 : (P : ℕ) ^ sc.n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ (G.aux_sym_447 : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 32 * G.aux_sym_447 := (div_le_iff₀ hQR).1 hX
        nlinarith
      exact_mod_cast this.trans h_step_27067
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.aux_sym_10933 α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    have h_step_22776 : AuxNs2909 fun o (α : Fin G.n) => G.X α o := by
      have h0 := G.aux_sym_4795.comp (aux_lem_30302 (AddMonoidHom.fst _ _) Prod.fst_surjective)
      exact h0
    obtain ⟨E, hE⟩ := w.alg_hom_zmod_exists_lem_4 h_step_32314 sc.n (q := fun α : Fin G.n => G.aux_sym_10933 α) G.B₀ h_step_55255 hBN
      (fun α => aux_decl_574 γ₀ (aux_decl_574 γ (G.X α))) ((h_step_22776.aux_decl_574 γ).aux_decl_574 γ₀)
    have h_step_1806 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤ sc.τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le h_step_27067
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.aux_sym_447 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR h_step_27067
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.aux_sym_3445]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans h_step_1806⟩

end aux_sym_9833.Field.AuxNs6046
