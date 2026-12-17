module
public import Proofs.NumberField.NumberFieldMvpolyMatrix37
public import Proofs.MvPolynomial.MvpolyMatrixDet72
public import Proofs.Matrix.MatrixDetFinset7
public import Proofs.Matrix.MatrixDetSubmoduleNeZero6
public import Proofs.Matrix.MatrixDetSubmodule
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open MvPolynomial Matrix aux_sym_5167.V.aux_sym_7037

namespace AuxNs1874

theorem aux_lem_15672 : finrankSubmoduleSumDef_3 := by
  intro F V _ _ _ _ U m hm h0 aux_sym_2955 w hw
  classical
  obtain ⟨b, h_step_5851, h_step_26873, hli⟩ := exists_linearIndependent F U
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  have hcard : Fintype.card b ≤ m := hli.fintype_card_le_finrank.trans hm
  have hw' : w ∈ Submodule.span F (Set.range ((↑) : b → V)) := by rw [Subtype.range_coe, h_step_26873]; exact hw
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F)).mp hw'
  obtain ⟨ι⟩ : Nonempty (b ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨Function.extend ι (fun x => f x • (x : V)) 0, fun j => ?_, ?_⟩
  · by_cases h : ∃ x, ι x = j
    · obtain ⟨x, rfl⟩ := h
      rw [ι.injective.extend_apply]; exact aux_sym_2955 _ _ (h_step_5851 x.2)
    · rw [Function.extend_apply' _ _ _ h]; exact h0
  · rw [← hf, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun j _ hj => ?_, Finset.sum_map]
    · exact Finset.sum_congr rfl fun x _ => ι.injective.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hj (by simp [← hx])]; rfl

theorem matrix_det_eq_of_sum_lem_2 {R E : Type} [CommRing R] {k : ℕ} (f : E → E → R) (I₀ : Fin k → E) (c : E → Fin k → R)
    (hl : ∀ e e', f e e' = ∑ i, c e i * f (I₀ i) e') (hr : ∀ e e', f e e' = ∑ i, c e' i * f e (I₀ i))
    (I I' : Fin k → E) :
    (Matrix.of fun a b => f (I a) (I' b)).det = (Matrix.of fun a i => c (I a) i).det *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')).det * (Matrix.of fun b i => c (I' b) i).det := by
  have hM : (Matrix.of fun a b => f (I a) (I' b)) = (Matrix.of fun a i => c (I a) i) *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')) * (Matrix.of fun b i => c (I' b) i)ᵀ := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc f (I a) (I' b) = ∑ i, c (I a) i * f (I₀ i) (I' b) := hl _ _
      _ = ∑ i, c (I a) i * ∑ i', c (I' b) i' * f (I₀ i) (I₀ i') :=
          Finset.sum_congr rfl fun i _ => by rw [← hr]
      _ = ∑ i', ∑ i, c (I a) i * f (I₀ i) (I₀ i') * c (I' b) i' := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

theorem aux_lem_5012 {E τ κ : Type} [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
    (t₀ t₁ : τ) (ε : auxDef_35 g τ → κ) (e e' : E) :
    aux_sym_388 (2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2)
      (aux_sym_201 t₀ t₁ ε e e') := by
  classical
  set σ := (κ × E) ⊕ (τ → E × E)
  have hw : ∀ j b t p, aux_sym_388 2 (aux_sym_257 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ))
      j b e e' t p) := by
    intro j b t p
    have h1 : aux_sym_388 2 (1 : MvPolynomial σ ℤ) := by
      simpa using (aux_lem_31905 σ σ 2 0 0 0).2.2.2.1 (1 : ℤ) (by norm_num)
    have hX : ∀ v, aux_sym_388 2 (X v : MvPolynomial σ ℤ) := fun v =>
      (aux_lem_31905 σ σ 1 2 (X v) 0).1 (by norm_num) ((aux_lem_31905 σ σ 0 0 0 0).2.2.1 v)
    have h_step_26865 : ∀ v v', aux_sym_388 2 (X v * X v' : MvPolynomial σ ℤ) := fun v v' =>
      (aux_lem_31905 σ σ 1 1 (X v) (X v')).2.2.2.2.2.2.1 ((aux_lem_31905 σ σ 0 0 0 0).2.2.1 v)
        ((aux_lem_31905 σ σ 0 0 0 0).2.2.1 v')
    unfold aux_sym_257
    split_ifs
    all_goals first | exact h1 | exact (aux_lem_31905 σ σ 2 0 0 0).2.1 | exact hX _ | exact h_step_26865 _ _
  unfold aux_sym_201
  have hq : ∀ j b q, aux_sym_388 (Fintype.card τ * 2 + 1)
      ((∏ t, aux_sym_257 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) *
        X (Sum.inr q)) := by
    intro j b q
    have hp := ((aux_lem_31905 σ τ 2 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun t => aux_sym_257 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t))
      fun t _ => hw j b t (q t)).2
    rw [Finset.card_univ] at hp
    exact (aux_lem_31905 σ σ _ 1 _ _).2.2.2.2.2.2.1 hp ((aux_lem_31905 σ σ 0 0 0 0).2.2.1 _)
  have hsq : ∀ j b, aux_sym_388 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ)
      (∑ q : τ → E × E, (∏ t, aux_sym_257 t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t
        (q t)) * X (Sum.inr q)) := by
    intro j b
    have := ((aux_lem_31905 σ (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun q _ => hq j b q).1
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod] at this; exact this
  have h_step_25894 : (aux_sym_361 t₀ t₁).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have aux_sym_8090 : ∀ j, aux_sym_388 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2)
      (∑ b ∈ aux_sym_361 t₀ t₁, ∑ q : τ → E × E, (∏ t, aux_sym_257 t₀ t₁
        (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) * X (Sum.inr q)) := by
    intro j
    have := ((aux_lem_31905 σ Bool _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (aux_sym_361 t₀ t₁) _ fun b _ => hsq j b).1
    exact (aux_lem_31905 σ σ _ _ _ 0).1 (by omega) this
  have := ((aux_lem_31905 σ (Fin (g ^ 2)) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun j _ => aux_sym_8090 j).1
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact (aux_lem_31905 σ σ _ _ _ 0).1 (by omega) this

theorem eval_ne_zero_lem_2 {F E τ : Type} [Field F] [CharZero F] [Fintype E] [DecidableEq E] [Fintype τ]
    [DecidableEq τ] {g k : ℕ} (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)
    (ht₁ : (∃ t, t ≠ t₀) → t₁ ≠ t₀) (hInv : AuxNs5607) (hsym : ∀ t, (B t).IsSymm)
    (h_step_3790 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u) (hli : LinearIndependent F B)
    (hH : Submodule.span F (Set.range H) = ⊤) (col : Fin k → τ × E) (I₀ : Fin k → E) (c : E → Fin k → F)
    (aux_sym_7047 : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t)) (A₀ : Matrix (Fin k) (Fin k) F)
    (hA : ∀ i j, A₀ i j = H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2) (h_step_15243 : A₀.det ≠ 0) (h_step_5822 : k ≤ g)
    (hk : 0 < k) :
    ∃ p : auxDef_35 g τ × Fin g → F, eval p (Matrix.of fun i i' => aux_sym_198 H B t₀ t₁ (I₀ i) (I₀ i')).det ≠ 0 := by
  classical
  set aux_sym_9057 : τ → Matrix (Fin k) (Fin k) F := fun t => Matrix.of fun i i' => H (I₀ i) ⬝ᵥ B t *ᵥ H (I₀ i') with h_step_16121
  have h_step_593 : ∀ t, (aux_sym_9057 t).IsSymm := fun t => by
    show (aux_sym_9057 t)ᵀ = aux_sym_9057 t
    exact Matrix.ext fun i i' => by simp [h_step_16121, h_step_3790 t (H (I₀ i'))]
  have aux_sym_5181 : ∀ x : Fin k → F, (∀ t, aux_sym_9057 t *ᵥ x = 0) → x = 0 := by
    intro x hx
    set y : Fin g → F := ∑ i', x i' • H (I₀ i') with hy
    have hy1 : ∀ t i, H (I₀ i) ⬝ᵥ B t *ᵥ y = 0 := by
      intro t i
      have := congrFun (hx t) i
      simp only [h_step_16121, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [hy, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [← this]; exact Finset.sum_congr rfl fun i' _ => by simp only [dotProduct, mulVec]; ring
    have hy2 : ∀ t, B t *ᵥ y = 0 := fun t => eq_zero_of_submodule_lem_8 H hH _ fun e => by
      rw [dotProduct_comm, dotProduct_mulVec, aux_sym_7047, sum_dotProduct]
      simp only [smul_dotProduct, ← dotProduct_mulVec, hy1, smul_eq_mul, mul_zero, Finset.sum_const_zero]
    apply Matrix.eq_zero_of_vecMul_eq_zero h_step_15243
    funext j
    have h0 : y ⬝ᵥ B (col j).1 *ᵥ H (col j).2 = 0 := by rw [h_step_3790, hy2, dotProduct_zero]
    rw [Pi.zero_apply, ← h0, hy, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    show ∑ i, x i * A₀ i j = ∑ i, x i * (H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2)
    simp only [hA]
  have h_step_48158 : Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) =
      ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr aux_sym_8036)
    apply hφ
    have hδ : ∀ t, φ (fun j => if t = j then 1 else 0) = 0 := by
      have h_step_50466 : ∑ t, φ (fun j => if t = j then 1 else 0) • B t = 0 := by
        refine Matrix.ext fun a b => ?_
        have hm := hle (Submodule.subset_span ⟨(Pi.single a 1, Pi.single b 1), rfl⟩)
        rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hm
        simpa [Matrix.sum_apply, mul_comm] using hm
      intro t
      exact linearIndependent_iff'.mp hli Finset.univ _ h_step_50466 t (Finset.mem_univ t)
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [hδ]
  set h_step_38201 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det
    with h_step_13381
  set h_step_1881 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (X t).2
      else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det with h_step_34401
  let pt : (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) → (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) →
      auxDef_35 g τ × Fin g → F := fun aux_sym_8820 aux_sym_7894 v =>
    (if v.1.2.2.2 then (if v.1.2.1 then aux_sym_7894 v.1.1 v.1.2.2.1 else aux_sym_8820 v.1.1 v.1.2.2.1).2
      else (if v.1.2.1 then aux_sym_7894 v.1.1 v.1.2.2.1 else aux_sym_8820 v.1.1 v.1.2.2.1).1) v.2
  have hα : ∀ aux_sym_8820 aux_sym_7894 j i i', eval (pt aux_sym_8820 aux_sym_7894) (Matrix.of fun s t => aux_sym_7892 H B t₀ t₁ j false (I₀ i) (I₀ i') t s).det =
      h_step_38201 (aux_sym_8820 j) i i' := by
    intro aux_sym_8820 aux_sym_7894 j i i'
    rw [RingHom.map_det]; simp only [h_step_13381, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [eval_eq_lem_52, pt]
  have hβ : ∀ aux_sym_8820 aux_sym_7894 j i i', eval (pt aux_sym_8820 aux_sym_7894) (Matrix.of fun s t => aux_sym_7892 H B t₀ t₁ j true (I₀ i) (I₀ i') t s).det =
      h_step_1881 (aux_sym_7894 j) i i' := by
    intro aux_sym_8820 aux_sym_7894 j i i'
    rw [RingHom.map_det]; simp only [h_step_34401, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [eval_eq_lem_52, pt]
  have aux_sym_5060 : ∀ aux_sym_8820 aux_sym_7894, (eval (pt aux_sym_8820 aux_sym_7894)).mapMatrix (Matrix.of fun i i' => aux_sym_198 H B t₀ t₁ (I₀ i) (I₀ i')) =
      ∑ j, (h_step_38201 (aux_sym_8820 j) + if t₁ = t₀ then 0 else h_step_1881 (aux_sym_7894 j)) := fun aux_sym_8820 aux_sym_7894 => Matrix.ext fun i i' => by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply]
    unfold aux_sym_198; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    by_cases h : t₁ = t₀
    · rw [show aux_sym_361 t₀ t₁ = {false} from if_pos h, Finset.sum_singleton, hα]
      simp [h]
    · rw [show aux_sym_361 t₀ t₁ = Finset.univ from if_neg h, Fintype.sum_bool, hα, hβ]
      rw [if_neg h, Matrix.add_apply, add_comm]
  obtain ⟨h_step_2604, hmem, aux_sym_6395⟩ := hInv F τ k aux_sym_9057 h_step_593 aux_sym_5181
  by_cases aux_sym_8036 : t₁ = t₀
  · have aux_sym_3246 : ∀ t, t = t₀ := fun t => by_contra fun h => (ht₁ ⟨t, h⟩) aux_sym_8036
    letI : Unique τ := ⟨⟨t₀⟩, aux_sym_3246⟩
    have h_step_41374 : ∀ X, h_step_38201 X = aux_sym_9057 t₀ := fun X => Matrix.ext fun i i' => by
      simp [h_step_13381, h_step_16121, Matrix.det_unique, aux_sym_3246 default]
    have h_step_10496 : h_step_2604 ∈ Submodule.span F {aux_sym_9057 t₀} := by
      refine (Submodule.span_le.mpr ?_) hmem
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · rw [aux_sym_3246 t]; exact Submodule.subset_span rfl
      · rw [aux_sym_3246 t, aux_sym_3246 t', sub_self]; exact Submodule.zero_mem _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h_step_10496
    have hb : (aux_sym_9057 t₀).det ≠ 0 := by intro h0; apply aux_sym_6395; rw [← ha, Matrix.det_smul, h0, mul_zero]
    refine ⟨pt (fun _ _ => 0) (fun _ _ => 0), ?_⟩
    have hm := aux_sym_5060 (fun _ _ => 0) (fun _ _ => 0)
    rw [RingHom.map_det]
    erw [hm]
    simp only [aux_sym_8036, if_true, add_zero, h_step_41374, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul F, Matrix.det_smul]
    have hg : (g : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by simpa using pow_ne_zero 2 hg)) hb
  · have h_step_18328 : h_step_38201 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [h_step_13381, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₁ fun s => by simp [aux_sym_8036]
    have h_step_23628 : h_step_1881 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [h_step_34401, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₀ fun s => by simp
    set U : Set (Matrix (Fin k) (Fin k) F) := {M | ∃ X Y, M = h_step_38201 X + h_step_1881 Y} with hU
    have hle : Submodule.span F (Set.range aux_sym_9057 ∪ {N | ∃ t t' C, N = aux_sym_9057 t * C * aux_sym_9057 t' - aux_sym_9057 t' * C * aux_sym_9057 t}) ≤
        Submodule.span F U := by
      rw [Submodule.span_le]
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · refine Submodule.span_mono ?_ (aux_lem_26999 F τ g k B (fun i => H (I₀ i)) t₀ h_step_48158 t)
        rintro _ ⟨X, rfl⟩; exact ⟨X, fun _ => 0, by rw [h_step_23628, add_zero]⟩
      · refine Submodule.span_mono ?_
          (aux_lem_18331 F τ g k B (fun i => H (I₀ i)) t₀ t₁ (Ne.symm aux_sym_8036) hsym h_step_48158 t t' C)
        rintro _ ⟨Y, rfl⟩; exact ⟨fun _ => 0, Y, by rw [h_step_18328, zero_add]⟩
    have hdim : Module.finrank F (Matrix (Fin k) (Fin k) F) ≤ g ^ 2 := by
      have := Nat.mul_le_mul h_step_5822 h_step_5822
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]; nlinarith [this]
    have aux_sym_4595 : ∀ (a : F) M, M ∈ U → a • M ∈ U := by
      rintro a _ ⟨X, Y, rfl⟩
      refine ⟨Function.update X t₁ (a • (X t₁).1, (X t₁).2), Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2), ?_⟩
      rw [smul_add]
      congr 1
      · refine Matrix.ext fun i i' => ?_
        simp only [h_step_13381, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_sum_eq_of_matrix_lem_30 t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else
            (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht]) (fun s => by simp [aux_sym_8036, smul_dotProduct])
        simpa using this.symm
      · refine Matrix.ext fun i i' => ?_
        simp only [h_step_34401, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_sum_eq_of_matrix_lem_30 t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Y t).2 else if t = t₁ then
            H (I₀ i') ⬝ᵥ B s *ᵥ (Y t).2 else (Y t).1 ⬝ᵥ B s *ᵥ (Y t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht, ht])
          (fun s => by simp [aux_sym_8036, mulVec_smul, dotProduct_smul])
        simpa using this.symm
    have h_step_20435 : (0 : Matrix (Fin k) (Fin k) F) ∈ U := ⟨fun _ => 0, fun _ => 0, by rw [h_step_18328, h_step_23628, add_zero]⟩
    obtain ⟨u, hu, hsum⟩ := aux_lem_15672 F _ U (g ^ 2) hdim h_step_20435 aux_sym_4595 h_step_2604 (hle hmem)
    have hu' : ∀ j, ∃ X Y, u j = h_step_38201 X + h_step_1881 Y := fun j => hu j
    choose aux_sym_8820 aux_sym_7894 h_step_21008 using hu'
    refine ⟨pt aux_sym_8820 aux_sym_7894, ?_⟩
    have hm := aux_sym_5060 aux_sym_8820 aux_sym_7894
    rw [RingHom.map_det]
    erw [hm]
    simp only [aux_sym_8036, if_false]
    have hs : ∑ j, (h_step_38201 (aux_sym_8820 j) + h_step_1881 (aux_sym_7894 j)) = h_step_2604 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun j _ => (h_step_21008 j).symm
    rw [hs]; exact aux_sym_6395

end AuxNs1874

open AuxNs1874 in
public theorem aux_lem_10653 : AuxNs1874 := by
  intro hInv G G' hG s g k E τ F _ _ _ _ _ _ H B col hs hsym hli hH N hrank
  classical
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  have hN : ∀ e q, N e q = H e ⬝ᵥ B q.1 *ᵥ H q.2 := fun _ _ => rfl
  have h_step_3790 : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u := fun t u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hsym t).eq, dotProduct_comm]
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; subst h0
      have hz : ∀ e q, N e q = 0 := fun e q => by
        have := congrFun (hrank.2 ![q]) ![e]
        simpa [aux_sym_4365, Matrix.det_fin_one] using this
      apply hli.ne_zero t₀
      have aux_sym_6589 : ∀ e', B t₀ *ᵥ H e' = 0 := fun e' => eq_zero_of_submodule_lem_8 H hH _ fun e => by
        rw [dotProduct_comm]; exact hz e (t₀, e')
      have aux_sym_10077 : ∀ a, B t₀ a = 0 := fun a => eq_zero_of_submodule_lem_8 H hH _ fun e' => by
        have := congrFun (aux_sym_6589 e') a; simpa [mulVec] using this
      exact Matrix.ext fun a b => by simpa using congrFun (aux_sym_10077 a) b
    · exact h0
  have hng : Fintype.card τ ≤ g ^ 2 := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix, Module.finrank_self, sq] using this
  obtain ⟨I₀, hA, c, hc⟩ := aux_lem_20375 E (τ × E) F k N col hrank
  set A₀ : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => N (I₀ i) (col j) with hA₀
  have h_step_15243 : A₀.det ≠ 0 := hA
  have h_step_5822 : k ≤ g := by
    have hmul : A₀ = (Matrix.of fun i a => H (I₀ i) a) *
        (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F) := by
      refine Matrix.ext fun i j => ?_; simp [hA₀, hN, Matrix.mul_apply, dotProduct]
    have h1 := Matrix.rank_of_isUnit A₀ ((Matrix.isUnit_iff_isUnit_det A₀).mpr (isUnit_iff_ne_zero.mpr h_step_15243))
    have h2 := Matrix.rank_mul_le_right (Matrix.of fun i a => H (I₀ i) a)
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    have h3 := Matrix.rank_le_card_height
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    rw [← hmul, h1] at h2; simp at h2 h3; omega
  have aux_sym_7047 : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t) := fun e t => by
    have := eq_zero_of_submodule_lem_8 H hH (H e ᵥ* B t - ∑ i, c e i • (H (I₀ i) ᵥ* B t)) fun a => by
      rw [sub_dotProduct, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec]
      rw [sub_eq_zero]; exact hc e (t, a)
    exact sub_eq_zero.mp this
  have hleft : ∀ e t a, H e ⬝ᵥ B t *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B t *ᵥ H a) := fun e t a => hc e (t, a)
  have hright : ∀ e t a, H a ⬝ᵥ B t *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B t *ᵥ H (I₀ i)) := fun e t a => by
    rw [h_step_3790 t (H a), hleft]; exact Finset.sum_congr rfl fun i _ => by rw [h_step_3790 t (H (I₀ i))]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : τ, (∃ t, t ≠ t₀) → t₁ ≠ t₀ := by
    by_cases h : ∃ t, t ≠ t₀
    · obtain ⟨t, ht⟩ := h; exact ⟨t, fun _ => ht⟩
    · exact ⟨t₀, fun h' => absurd h' h⟩
  have h_step_32090 : Fintype.card (auxDef_35 g τ) ≤ Fintype.card (Fin (4 * g ^ 4)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := Nat.mul_le_mul_left (g ^ 2) hng
    nlinarith [this]
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le h_step_32090
  set M₀ : Matrix (Fin k) (Fin k) (MvPolynomial (auxDef_35 g τ × Fin g) F) :=
    Matrix.of fun i i' => aux_sym_198 H B t₀ t₁ (I₀ i) (I₀ i') with h_step_7816
  set h_step_15726 := C ((A₀.det)⁻¹ ^ 2) * M₀.det with h_step_19190
  have aux_sym_2099 : ∀ I, aux_sym_4365 N col I = (Matrix.of fun a i => c (I a) i).det * A₀.det := fun I => by
    rw [← Matrix.det_mul]; unfold aux_sym_4365; congr 1
    refine Matrix.ext fun a j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, hA₀]; rw [hc]
  have h_step_11941 : ∀ I : Fin k → E, (Matrix.of fun a i => (C (c (I a) i) : MvPolynomial (auxDef_35 g τ × Fin g) F)).det =
      C (Matrix.of fun a i => c (I a) i).det := fun I => by rw [RingHom.map_det]; rfl
  have key : ∀ I I', C (aux_sym_4365 N col I * aux_sym_4365 N col I') * h_step_15726 =
      (Matrix.of fun a b => aux_sym_198 H B t₀ t₁ (I a) (I' b)).det := fun I I' => by
    rw [matrix_det_eq_of_sum_lem_2 (aux_sym_198 H B t₀ t₁) I₀ (fun e i => C (c e i))
      (fun e e' => sum_eq_lem_299 H B t₀ t₁ I₀ c hleft aux_sym_7047 e e')
      (fun e e' => sum_eq_lem_749 H B t₀ t₁ I₀ c hright aux_sym_7047 e e') I I']
    beta_reduce
    rw [h_step_11941, h_step_11941, h_step_19190, aux_sym_2099, aux_sym_2099]
    have hs : (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
        (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det := by
      rw [show (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
          (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det *
            (A₀.det * (A₀.det)⁻¹) ^ 2 by ring, mul_inv_cancel₀ h_step_15243, one_pow, mul_one]
    rw [← mul_assoc, ← map_mul, hs, map_mul, h_step_7816]; ring
  refine ⟨hk, rename (Prod.map ε id) h_step_15726, ?_, ?_, fun I I' m => ?_⟩
  · intro h0
    have hinj : Function.Injective (Prod.map ε (id : Fin g → Fin g)) := ε.injective.prodMap Function.injective_id
    have h_step_37133 : h_step_15726 = 0 := rename_injective _ hinj (h0.trans (map_zero _).symm)
    obtain ⟨p, hp⟩ : ∃ p, eval p M₀.det ≠ 0 :=
      eval_ne_zero_lem_2 H B t₀ t₁ ht₁ hInv hsym h_step_3790 hli hH col I₀ c aux_sym_7047 A₀ (fun i j => rfl) h_step_15243 h_step_5822 hk
    apply hp
    have := congrArg (eval p) h_step_37133
    rw [h_step_19190, map_mul, eval_C, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (inv_ne_zero h_step_15243))
  · have h1 : M₀.det.IsHomogeneous (∑ _i : Fin k, (2 * Fintype.card τ - 2)) :=
      det_sum_of_mvpoly_lem _ _ fun i i' => aux_lem_15079 H B t₀ t₁ _ _
    have h2 := (isHomogeneous_C (auxDef_35 g τ × Fin g) ((A₀.det)⁻¹ ^ 2)).mul h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add] at h2
    convert h2.rename_isHomogeneous (f := Prod.map ε id) using 1
    exact Nat.mul_comm _ _
  · refine ⟨(sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)
      (Matrix.of fun a b => aux_sym_201 t₀ t₁ ε (I a) (I' b)).det).coeff m, ?_, ?_, ?_⟩
    · have := AuxNs1042.det ((sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)).toRingHom.mapMatrix
        (Matrix.of fun a b => aux_sym_201 t₀ t₁ ε (I a) (I' b))) fun a b => aux_lem_25560 t₀ t₁ ε _ _
      rw [← RingHom.map_det] at this
      simpa using this m
    · have aux_sym_6395 := (aux_lem_31905 ((Fin (4 * g ^ 4) × E) ⊕ (τ → E × E)) (Fin k) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun a b => aux_sym_201 t₀ t₁ ε (I a) (I' b)) fun a b => aux_lem_5012 t₀ t₁ ε (I a) (I' b)
      have aux_sym_8282 := (aux_lem_31905 (Fin (4 * g ^ 4) × E) (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ aux_sym_6395 m
      refine (aux_lem_31905 (τ → E × E) (τ → E × E) _ _ _ 0).1 ?_ aux_sym_8282
      rw [Fintype.card_fin]
      have h_step_43943 := hG.1
      have hE : Fintype.card E ≤ G^[0] s := by simp; omega
      have hg0 : g ≤ G^[0] s := by simp; omega
      have h_step_266 := h_step_43943.aux_sym_351 hE hE
      have hgg := h_step_43943.aux_sym_351 hg0 hg0
      have hn1 : Fintype.card τ ≤ G^[0 + 1] s := hng.trans (by rw [sq]; exact hgg)
      have aux_sym_5406 := h_step_43943.aux_sym_32 h_step_266 hn1
      have h3 : ∀ x, x ≤ G^[2] s → x ≤ G^[3] s := fun x hx => h_step_43943.up hx (by norm_num)
      have hX1 := h_step_43943.aux_le_lem_152 s
      have h_step_33812 := h3 _ aux_sym_5406
      have hn3 := h3 _ (h_step_43943.up hn1 (by norm_num))
      have hg3 := h3 _ (h_step_43943.up (show g ^ 2 ≤ G^[0 + 1] s by rw [sq]; exact hgg) (by norm_num))
      have aux_sym_9068 : k ≤ G^[3] s := h_step_5822.trans ((show g ≤ s by omega).trans (h_step_43943.aux_sym_582 3 s))
      have aux_sym_10106 : 6 * G^[3] s ≤ G^[3] s * G^[3] s := Nat.mul_le_mul_right _ (by omega)
      have hsum : 2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2 + k ≤
          G^[3] s * G^[3] s := by omega
      have h_step_26865 := h_step_43943.aux_sym_351 (le_refl (G^[3] s)) (le_refl (G^[3] s))
      have h_step_45379 := h_step_43943.aux_sym_351 (h_step_43943.up (le_refl (G^[3] s)) (by norm_num : 3 ≤ 3 + 1)) h_step_26865
      exact hG.le ((Nat.mul_le_mul aux_sym_9068 hsum).trans h_step_45379) (by norm_num)
    · have hsub : (fun q : Fin (4 * g ^ 4) × Fin g => ∑ e, C (H e q.2) * X (q.1, e)) ∘ Prod.map ε id =
          aux_sym_9237 (κ := Fin (4 * g ^ 4)) H ε := rfl
      rw [← coeff_C_mul, aeval_rename, hsub]
      have h2 : C (aux_sym_4365 N col I * aux_sym_4365 N col I') * aeval (aux_sym_9237 H ε) h_step_15726 =
          aeval (aux_sym_9237 H ε) (C (aux_sym_4365 N col I * aux_sym_4365 N col I') * h_step_15726) := by
        simp only [map_mul, aeval_C, algebraMap_eq]
      rw [h2, key, AlgHom.map_det]
      have h3 : (aeval (aux_sym_9237 H ε)).mapMatrix (Matrix.of fun a b => aux_sym_198 H B t₀ t₁ (I a) (I' b)) =
          (auxDef_9988 H B).mapMatrix (Matrix.of fun a b => aux_sym_201 t₀ t₁ ε (I a) (I' b)) :=
        Matrix.ext fun a b => by
          rw [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.of_apply,
            Matrix.of_apply, aeval_lem_9]
      rw [h3, ← RingHom.map_det]
      simp only [auxDef_9988, RingHom.comp_apply, coeff_map]
      rfl

end aux_sym_5167.aux_sym_6953.AuxNs6656
