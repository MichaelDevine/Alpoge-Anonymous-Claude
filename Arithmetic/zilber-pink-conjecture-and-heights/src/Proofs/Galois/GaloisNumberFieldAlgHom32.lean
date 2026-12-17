module
public import Proofs.Galois.GaloisNumberFieldAlgHom44
public import Proofs.Measure.MeasureGaloisNumberFieldLe358
public import Proofs.NumberField.NumberFieldZmodFinset
public import Proofs.Galois.GaloisNumberFieldAlgHomLe72
public import Proofs.Galois.GaloisNumberFieldRingHom4
public import Proofs.Galois.GaloisNumberFieldAlgHom38

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {sc : AuxStruct286} (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def algHomFinsetDef_19 (aux_sym_5531 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  aux_sym_4518 Finset.univ fun τ' => (aux_sym_5531 G.n 0 τ').Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)

def algHomFinsetDef_14 (aux_sym_5531 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  aux_sym_4518 ((Finset.range G.n \ {0}) ×ˢ Finset.univ) fun h_step_11866 =>
    (aux_sym_5531 (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M h_step_11866.1) (G.aux_sym_7269 h_step_11866.1 o)

theorem dist_le_of_alg_hom_lem_2 {g : aux_sym_6503} {p₀ : aux_sym_360 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : AuxNs423 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ}
    (hF : G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (aux_sym_1930 : 0 < G.n)
    (aux_sym_5531 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.M k) sc.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc.τ ε₀) :
    dist (G.finsetDef_81 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531)
      (G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 ⊞₂ G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531) ≤
      20 * sc.e := by
  classical
  have hω : w.AuxStruct101 sc.ω := hF.aux_sym_7415.2.2.1.2.1
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_2
  have aux_sym_6653 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have aux_sym_10160 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans w.card_le_lem_138
  have hc : w.aux_sym_9065 ≤ sc.T := by
    have h_step_42554 : w.aux_sym_9065 ^ 10 ≤ sc.T := hF.aux_sym_7415.2.2.2
    have : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 10 := le_self_pow₀ aux_sym_10160 (by norm_num)
    linarith
  have h_step_43967 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.finrank_card_eq_lem, ← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h_step_35019 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let aux_sym_924 : ∀ k, aux_sym_1797 → aux_sym_8728 w.D (G.M k) := fun k o => zmodDef_268 (w.aux_decl_33 1) (G.M k) (G.aux_sym_7269 k o)
  have h_step_2853 : ∀ k, k ≤ G.n → AuxNs2909 (aux_sym_924 k) := fun k hk => G.aux_lem_26744 hk
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((aux_sym_5531 (G.n - 0) 0 1).names (aux_sym_924 0) (h_step_2853 0 (Nat.zero_le _)))
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).aux_sym_3831
  let V : Fin G.n → aux_sym_1797 → 𝓞 L := fun α => G.aux_sym_7269 α
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun h_step_11866 => (if h : h_step_11866.1 < G.n then ⟨h_step_11866.1, h⟩ else ⟨0, aux_sym_1930⟩, h_step_11866.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω (e i).2 (G.M i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => aux_sym_5531 (G.n - ((e i).1 : ℕ)) i.1 i.2
  have ha : ∀ α, AuxNs5949 sc.n (a α) := fun α => C.of_alg_hom_lem_14 _ _
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_lem_2.ne')
  have h_step_7273 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [h_step_7273, h_step_35019, aux_sym_6653]
  have hJ2 : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L),
      (J (k, τ')).Y (aux_sym_924 k) = (aux_sym_5531 (G.n - k) k τ').Y (aux_sym_924 k) := by
    intro k hk τ'
    show (aux_sym_5531 (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (aux_sym_924 k) = _
    rw [he k hk τ']
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.fld_2645]
  have h4 : 50 * w.aux_sym_9065 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.fld_440]
  have aux_sym_10342 : w.AuxNs6522 sc a V (G.finsetDef_81 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531) := by
    let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
    have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
    have aux_sym_2202 : (aux_sym_4518 s fun i => (J i).Y (aux_sym_924 i.1)) = G.finsetDef_81 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 := by
      refine aux_eq_lem_11186 fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hmem _ hi) τ'
    have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ hα
      refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
      rw [he k k.2]
    have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, h_step_43967]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hZ' : ∀ i ∈ s, AuxNs2909 (aux_sym_924 i.1) := fun i hi => h_step_2853 i.1 (hmem i hi).le
    have hV' : ∀ i ∈ s, V (e i).1 = w.algHomDef_175 1 (aux_sym_924 i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hmem _ hi)]
      exact (G.aux_eq_lem_1288 (hmem _ hi).le).symm
    have key := w.of_exp_log_lem_4 (sc := sc) (q := fun i => G.M i.1) s hcard hN1 e hinj a ha0 ha J
      hω hε₀ (fun i => aux_sym_924 i.1) hZ' V hV' hF.fld_2091 h1 h2 hF.fld_5 hF.log_fld_12 h3 h4
    rw [aux_sym_2202] at key
    exact key
  have aux_sym_7983 : w.AuxNs6522 sc a V
      (G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 ⊞₂ G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531) := by
    let s₂ : Finset (ℕ × (L ≃ₐ[ℚ] L)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
    have h_step_8116 : ∀ i ∈ s₂, i.1 < G.n ∧ i.1 ≠ 0 := by
      intro i hi
      have h := (Finset.mem_product.1 hi).1
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at h
      exact h
    let e₁ : (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) := fun τ' => (⟨0, aux_sym_1930⟩, τ')
    let J₁ : ∀ τ' : L ≃ₐ[ℚ] L, w.AuxStruct96 sc.ω (e₁ τ').2 (G.M 0) sc.n (a (e₁ τ')) G₀ G₀ e₀ sc.τ ε₀ :=
      fun τ' => aux_sym_5531 G.n 0 τ'
    have h_step_8572 : (aux_sym_4518 s₂ fun i => (J i).Y (aux_sym_924 i.1)) = G.algHomFinsetDef_14 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 := by
      refine aux_eq_lem_11186 fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (h_step_8116 _ hi).1 τ'
    have h_step_10108 : (aux_sym_4518 Finset.univ fun τ' => (J₁ τ').Y (aux_sym_924 0)) = G.algHomFinsetDef_19 w (fun r τ' => (C.S r τ').aux_sym_3831) aux_sym_5531 :=
      rfl
    have he₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        e₁ i = e₁ j → i = j := by
      intro i _ j _ hij
      simp only [e₁, Prod.mk.injEq] at hij
      exact hij.2
    have he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (h_step_8116 _ hi).1, he l (h_step_8116 _ hj).1] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have h_step_43119 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ s₂, e₁ i ≠ e j := by
      rintro τ' _ ⟨k, τ''⟩ hj hij
      rw [he k (h_step_8116 _ hj).1] at hij
      simp only [e₁, Prod.mk.injEq, Fin.mk.injEq] at hij
      exact (h_step_8116 _ hj).2 hij.1.symm
    have ha0 : ∀ α, (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), e₁ i ≠ α) → (∀ j ∈ s₂, e j ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ h₁ h₂
      by_cases hk : (k : ℕ) = 0
      · refine absurd ?_ (h₁ τ' (Finset.mem_univ _))
        simp only [e₁, Prod.mk.injEq, and_true]
        exact Fin.ext hk.symm
      · refine absurd ?_ (h₂ ((k : ℕ), τ') (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩))
        · rw [he k k.2]
        · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          exact ⟨k.2, hk⟩
    have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card + s₂.card ≤ (G.n + 1) * Fintype.card w.D := by
      have aux_sym_4074 : s₂.card ≤ G.n * Fintype.card w.D := by
        rw [Finset.card_product, Finset.card_univ, h_step_43967]
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
      rw [Finset.card_univ, h_step_43967]
      nlinarith
    have hV₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), V (e₁ i).1 = w.algHomDef_175 1 (aux_sym_924 0) :=
      fun _ _ => (G.aux_eq_lem_1288 (Nat.zero_le _)).symm
    have hV₂ : ∀ i ∈ s₂, V (e i).1 = w.algHomDef_175 1 (aux_sym_924 i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (h_step_8116 _ hi).1]
      exact (G.aux_eq_lem_1288 (h_step_8116 _ hi).1.le).symm
    have h2' : 3600 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
      push_cast; linarith [hF.card_fld_8]
    have h_step_6129 : (50 * w.aux_sym_9065 * ((((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G := by
      push_cast; linarith [hF.card_fld_4]
    have key := aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs79.of_alg_hom_exp_lem w (sc := sc) (q₁ := fun _ => G.M 0)
      (q₂ := fun i => G.M i.1) Finset.univ s₂ hcard hN1 e₁ e he₁ he₂ h_step_43119 a ha0 ha J₁ J hω hε₀
      (fun _ => aux_sym_924 0) (fun _ _ => h_step_2853 0 (Nat.zero_le _)) (fun i => aux_sym_924 i.1)
      (fun i hi => h_step_2853 i.1 (h_step_8116 i hi).1.le) V hV₁ hV₂ hF.fld_2091 h1 h2' hF.fld_5 hF.log_fld_12 h3 h_step_6129
    rw [h_step_10108, h_step_8572] at key
    exact key
  refine aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6522.aux_le_lem_87 w aux_sym_10342 aux_sym_7983 hω hc (fun α => ?_)
    (aux_sym_9833.Field.AuxNs6046.GaloisNumberFieldNs116.alg_hom_zmod_mem_lem_2 w G hF aux_sym_1930)
  have h0 : aux_sym_297 (fun o => V α o ≠ V α o) = 0 := by
    exact aux_sym_4249.aux_sym_1256.AuxNs325.aux_eq_zero_lem_490 fun o h => h rfl
  rw [h0]
  linarith [sc.aux_sym_3445]

end aux_sym_9833.Field.AuxNs6046
