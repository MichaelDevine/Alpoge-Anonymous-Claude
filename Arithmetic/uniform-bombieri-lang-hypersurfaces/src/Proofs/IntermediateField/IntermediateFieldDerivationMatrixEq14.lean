import Proofs.Derivation.DerivationSubmoduleLe
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq2
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndepEq
import Proofs.Derivation.DerivationSubmoduleLinearMapLe
set_option autoImplicit false

namespace AuxNs2186.AuxNs5749.C
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set Filter aux_sym_9017 aux_sym_9017.AuxNs2987
open aux_sym_9017.AuxNs2015 (aux_sym_5923)
open AuxNs5946 (aux_sym_7787)

theorem eq_of_derivation_card_lem (lim : aux_sym_9017.AuxNs5132) (rel : aux_sym_9017.auxDef_3761) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_7649 : aux_sym_9017.auxDef_12162) {k K σ : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : AuxStruct153 z D) [Algebra aux_sym_7787 k]
    (aux_sym_3939 : AuxNs15 aux_sym_7787 k) {μ : ValuationSubring K → ℕ} {m : ℕ} {g : K} (aux_sym_6713 : g ≠ 0)
    (aux_sym_1573 : aux_sym_1905 D μ m (fun O => (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (g ^ (Fintype.card σ + 1))) :
    span (adjoin k (range z)) {x | aux_sym_1905 D μ (m + 1) (fun _ => 1) x} = ⊤ := by
  have aux_sym_4889 := f.fg
  classical
  let _ : Algebra aux_sym_7787 K := ((algebraMap k K).comp (algebraMap aux_sym_7787 k)).toAlgebra
  have : IsScalarTower aux_sym_7787 k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, aux_sym_3823⟩ := aux_decl_19 aux_sym_3939
  obtain ⟨aux_sym_9634, aux_sym_2622⟩ := aux_sym_9017.AuxNs2987.aux_sym_60 f.tb
  have := f.fin
  have : IsScalarTower aux_sym_7787 (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have h_step_43305 : AuxNs15 aux_sym_7787 (adjoin k (range z)) := AuxNs15.trans aux_sym_3939 aux_sym_9634
  have fK' : AuxNs15 aux_sym_7787 K := AuxNs15.trans aux_sym_3939 aux_sym_4889
  have := aux_sym_5923 h_step_43305
  have := aux_sym_5923 fK'
  obtain ⟨Z, h_step_29746, aux_sym_7014, aux_sym_619⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis aux_sym_7787 Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, alg_hom_lem_93 aux_sym_3823 aux_sym_2622, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (aux_sym_7649 aux_sym_7787 _ h_step_43305 _ Z h_step_29746).1
  obtain ⟨D₁, f₁, -⟩ := (aux_sym_7649 aux_sym_7787 K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨aux_sym_7014, congrFun aux_sym_619⟩)]
    exact alg_hom_lem_93 aux_sym_3823 f.tb)).1
  have r := (rel aux_sym_7787 k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [aux_sym_619]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (aux_sym_7014 i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := aux_sym_5807 k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := AuxNs5267.aux_sym_9203.aux_lem_87 (k := aux_sym_7787)
  obtain ⟨M, aux_sym_6060, aux_sym_3479, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span aux_sym_7787 (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((aux_sym_606 red f₀ f₁ (aux_decl_721 b d0) (pow_ne_zero _ aux_sym_6713) l.succ_pos aux_sym_6060 aux_sym_3479 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x aux_sym_4537 => fun O o π u => ?_))
  have o' : aux_sym_10287 aux_sym_7787 O := o.aux_decl_44
  have h1 := aux_le_lem_338 z O
  have p0 : ∀ e : ℕ, 0 < O.valuation π ^ e := fun e => pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 u.1)) e
  have le : m - m ⌈/⌉ μ O ≤ m + 1 - (m + 1) ⌈/⌉ μ O := by
    have := aux_sym_9017.AuxNs2488.aux_le_lem_4544 m 1 (μ O)
    have := aux_sym_9017.AuxNs2488.aux_lem_26977 1 (μ O)
    omega
  generalize m + 1 - (m + 1) ⌈/⌉ μ O = e at le ⊢
  have w := ((r O o _ _ _).2 (aux_sym_1573 O o π u)).smul (g' := (π ^ (m - m ⌈/⌉ μ O))⁻¹)
    (γ' := O.valuation (π ^ e)⁻¹ * (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (mul_le_mul' (by
      rw [map_inv₀, map_inv₀, map_pow, map_pow]
      exact inv_anti₀ (p0 e) (pow_le_pow_of_le_one zero_le u.2.1.le le)) le_rfl)
  rw [mul_comm (_ : K)⁻¹, mul_inv_cancel_right₀ (pow_ne_zero _ u.1)] at w
  have h_step_31829 : (π ^ e)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ u.1)
  have hG := (span_le (p := submoduleDef_60 D₁ ((l + 1) * m) (O.valuation (π ^ e)⁻¹ ^ (l + 1) * (ht z O)⁻¹) aux_sym_7787 o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show aux_sym_6738 D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      rw [mul_pow, mul_left_comm]
      generalize O.valuation (π ^ e)⁻¹ = B
      simp only [map_mul, map_prod, map_pow]
      refine mul_le_mul' le_rfl (aux_sym_10243 h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (aux_sym_7014 i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun aux_sym_619 i)).trans_le (aux_le_lem_7029 z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2)
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (aux_le_lem_7029 b O i))).trans (hl O o.2))
  rw [mul_comm x]
  refine (r O o _ _ _).1 ((lm O o' m _ h_step_31829 ?_ x aux_sym_4537).smul (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ u.1), map_one]))
  rw [pow_one, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h_step_31829)) _) (inv_lt_one_of_one_lt₀ h), fun y q => hG q⟩
  refine .inr ⟨fun y q => aux_sym_6738.mono (hG q) (mul_le_of_le_one_right' (inv_le_one_of_one_le₀ h1)), fun y q =>
    (span_le (p := submoduleDef_60 D₁ _ _ aux_sym_7787 o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u' : aux_sym_6738 D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((aux_le_lem_7029 z O i).trans h.ge), by
    rw [show aux_sym_7980 D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u')
  rw [mul_one, mul_one, ← h, inv_one, one_pow, mul_one] at v
  exact v

theorem aux_sym_3849 (lim : aux_sym_9017.AuxNs5132) (rel : aux_sym_9017.auxDef_3761) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) : AuxNs2186.C.cardDef_9 := by
  rintro k K _ _ _ _ aux_sym_4889 σ _ _ z D f _ μ l aux_sym_3939 _ ⟨aux_sym_7933, y, g, ty, n, hg⟩ m hm
  obtain ⟨r, -, ch⟩ := aux_sym_10921 k K aux_sym_4889 σ z D f
  obtain ⟨D', f', -⟩ := (aux_sym_7649 k K aux_sym_4889 σ y ty).1
  obtain ⟨c, c0, hc⟩ := ch k σ y D' f'
  have eq : ∀ a w x, aux_sym_1905 D' μ a w (x * c ^ a) ↔ aux_sym_1905 D μ a w x := fun a w x =>
    forall₂_congr fun O o => forall₂_congr fun π _ => by rw [mul_right_comm, hc O o]
  have sp := eq_of_derivation_card_lem lim rel aux_sym_5807 aux_sym_7649 f' aux_sym_3939 (mul_ne_zero n (pow_ne_zero l c0))
    (aux_lem_14635 aux_sym_7975 f' ((eq _ _ _).2 (low fun a q => ((r μ l).1 _).1 (hg a q))) _)
  rw [mul_comm l] at sp
  refine aux_sym_9017.AuxNs4671.aux_sym_9646 (AuxNs2186.C.aux_sym_6930 D μ) (((r μ 0).1 _).2 C.aux_sym_6713) (aux_sym_4187 aux_sym_10921 aux_sym_7975 f μ) y (c := Fintype.card σ + 1) aux_sym_7933 n
    (mul_one g ▸ hg 1 (.inl rfl)) (fun i => mul_comm g _ ▸ hg _ (.inr ⟨i, rfl⟩)) (top_le_iff.1 fun x _ => ?_)
    (le_trans (by nlinarith [Nat.zero_le (Fintype.card σ * l), Nat.zero_le (l * l)]) hm)
  have q := pow_ne_zero ((Fintype.card σ + 1) * l + 1) c0
  rw [← mul_inv_cancel_right₀ q x]
  have le : span (adjoin k (range y)) {x | aux_sym_1905 D' μ ((Fintype.card σ + 1) * l + 1) (fun _ => 1) x} ≤
      (span (adjoin k (range y)) (AuxNs2186.C.aux_sym_6930 D μ ((Fintype.card σ + 1) * l + 1) : Set K)).comap
        (LinearMap.mulRight (adjoin k (range y)) (c ^ ((Fintype.card σ + 1) * l + 1))⁻¹) := span_le.2 fun a s =>
    Submodule.mem_comap.2 (subset_span (((r μ _).1 (a * _)).2 ((eq _ _ _).1 ((inv_mul_cancel_right₀ q a).symm ▸ s))))
  exact Submodule.mem_comap.1 (le (sp.ge (Submodule.mem_top (x := x * c ^ ((Fintype.card σ + 1) * l + 1)))))

end AuxNs2186.AuxNs5749.C
