import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationMvpolyMatrix17
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq7

set_option autoImplicit false
noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646.AuxNs6454
variable {s N n d a b : ℕ}

theorem aux_sym_378 {k : Type} [Field k] {f : aux_sym_123 N k} (p : f.IsHomogeneous 1) : ∃ c : Fin N → k, f = ∑ j, C (c j) * X j := by
  have p : f ∈ homogeneousSubmodule (Fin N) k 1 := p
  rw [homogeneousSubmodule_one_eq_span_X] at p
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 p
  exact ⟨c, by simp only [smul_eq_C_mul]⟩

theorem aux_sym_5205 (o : AuxStruct3) {k : Type} [Field k] [CharZero k] {F : aux_sym_6570 s N k} (aux_sym_3431 : AuxNs2921 n d a b F) (Y : Matrix (Fin N) (Fin N) k)
    (h : ∀ f ∈ aux_sym_407 d F, f.IsHomogeneous d → aux_sym_47 Y f ∈ aux_sym_407 d F) : ∃ μ : k, Y = μ • (1 : Matrix (Fin N) (Fin N) k) := by
  obtain ⟨G, aux_sym_8653, hG⟩ := o.fld_2015 s N n d a b k F aux_sym_3431
  have hh := fun j => (hG _).1 (Submodule.subset_span ⟨j, rfl⟩)
  have aux_sym_9482 := (o.aux_sym_3187 s N d k G fun j => (hh j).2).2.2.2.2.2.2.2.1 Y
  choose c hc using fun j => aux_sym_5752.aux_eq_lem_14170 G j (G j) (sub_mem ((hG _).2 ⟨h _ (hh j).1 (hh j).2, aux_sym_5752.of_matrix_lem_55 Y (hh j).2 aux_sym_3431.pos⟩) (Submodule.subset_span ⟨j, rfl⟩))
  simp only [add_sub_cancel, Function.update_eq_self] at hc
  simp only [hc, ← aux_sym_8653] at aux_sym_9482
  have z : mvpolyMatrixSumDef_6 (Y + (-((∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k))) • 1) F = 0 := by
    rw [aux_sym_5752.eq_of_matrix_lem_554, ((o.aux_sym_6299 s N k F).2.2.2.1 d aux_sym_3431.aux_sym_3079).2.2.1, ← mul_assoc, ← map_mul, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos aux_sym_3431.pos).ne'), aux_sym_9482,
      map_neg, neg_mul, map_sum, Finset.sum_mul, add_neg_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_one, add_mul, one_mul]
  generalize (∑ j, (1 + c j)) / (((s + 1) * d : ℕ) : k) = μ at z
  obtain ⟨I, hI⟩ := aux_sym_3431.trans
  have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => (Y + (-μ) • (1 : Matrix (Fin N) (Fin N) k)) r.1 r.2) (funext fun q =>
    ((o.aux_sym_6299 s N k F).2.2.2.2.2.2.1 _ I q).symm.trans (by rw [z]; rfl))
  refine ⟨μ, ?_⟩
  rw [← add_neg_eq_zero, ← neg_smul]
  exact Matrix.ext fun i j => congrFun this (i, j)

theorem aux_decl_50 (o : AuxStruct3) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : aux_sym_6570 s N k} (aux_sym_3431 : AuxNs2921 n d a b F) : (aux_sym_407 d F).IsPrime := by
  obtain ⟨⟨hG, aux_sym_10448, -⟩, sp, ln, -⟩ := aux_sym_3431.nice
  have sc := aux_sym_5205 o aux_sym_3431
  have st := o.sat N k (gen (aux_sym_6351 d F))
  have aux_sym_10007 := (o.gen N k _ (aux_sym_6351 d F)).1 k (RingHom.id k)
  have aux_sym_3555 := fun f => o.radical N _ k _ (aux_sym_6351 d F) aux_sym_10448 f k (RingHom.id k)
  have hI : ∀ f ∈ aux_sym_407 d F, ∀ x, aux_sym_7508 (gen (aux_sym_6351 d F)) (RingHom.id k) x → eval x f = 0 := fun f hf x hx => ((st.2.2.2.1 k _ x).1.2 hx).2 f hf
  obtain ⟨x₀, h₀⟩ : ∃ x, aux_sym_7508 (gen (aux_sym_6351 d F)) (RingHom.id k) x := by
    by_contra hn
    obtain ⟨α, hα⟩ := support_nonempty.2 aux_sym_3431.ne
    have := (Finset.mem_filter.1 (aux_sym_3431.aux_sym_3079 hα)).2 0
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne aux_sym_3431.pos.ne')
    exact one_ne_zero (congrFun (sp k (RingHom.id k) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
  obtain ⟨P, e, u, aux_sym_5409, le, hu, u₀, hs⟩ := split {x | aux_sym_7508 (gen (aux_sym_6351 d F)) (RingHom.id k) x} (aux_sym_407 d F) hI (fun x x0 h => ⟨x0, fun f hf => h f (st.1 hf)⟩)
    (fun x hx c c0 => (aux_sym_10007 _).1.2 ⟨smul_ne_zero c0 hx.1, fun j => (aux_lem_5346 (hG j) c x).trans (mul_eq_zero_of_left (((aux_sym_10007 x).1.1 hx).2 j) _)⟩) (fun x hx => by
      obtain ⟨ι, κ, h, h1, h2⟩ := aux_sym_10448 k _ x hx
      have h3 : eval x h * eval x (aux_sym_14 (aux_sym_6351 d F) ι κ) ≠ 0 := (map_mul (eval x) _ _).symm.trans_ne h2
      obtain ⟨P, aux_sym_5409, hP⟩ := o.fld_1914 N _ k (aux_sym_6351 d F ∘ ι) κ x (fun i => ((aux_sym_10007 x).1.1 hx).2 _) (right_ne_zero_of_mul h3)
      refine ⟨P, aux_sym_5409, fun f => (hP f).trans ⟨fun ⟨g, g1, g2⟩ => ⟨g, g1, st.1 (Ideal.span_mono (Set.range_comp_subset_range _ _) g2)⟩, fun ⟨g, g1, g2⟩ => ?_⟩⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
      obtain ⟨e, he⟩ := g2 l
      refine ⟨h * (X l ^ e * g), ?_, ?_⟩
      · rw [map_mul, map_mul, map_pow, eval_X]
        exact mul_ne_zero (left_ne_zero_of_mul h3) (mul_ne_zero (pow_ne_zero _ hl) g1)
      · rw [mul_assoc, mul_assoc]
        exact (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (aux_sym_6351 d F ∘ ι)))).2 (Set.forall_mem_range.2 h1) he) h₀
  have : ∀ i, ∃ c : Fin N → k, ∀ x, aux_sym_7508 (gen (aux_sym_6351 d F)) (RingHom.id k) x → ∀ l, eval x (u l) * x i = x l ^ e * ∑ j, c j * x j := fun i => by
    obtain ⟨f, p, q⟩ := ln e (fun l => u l * X i) (fun l => (hu l).mul (isHomogeneous_X _ _)) fun l l' => aux_sym_3555 _ fun x hx => by
      show eval x _ = 0
      rcases hs x hx with h | h
      · simp [h.2]
      · simp only [map_sub, map_mul, map_pow, eval_X, h]
        ring
    obtain ⟨c, rfl⟩ := aux_sym_378 p
    exact ⟨c, fun x hx l => by simpa [sub_eq_zero] using hI _ (q l) x hx⟩
  choose Y hY using this
  have aux_sym_3129 : ∀ x, aux_sym_7508 (gen (aux_sym_6351 d F)) (RingHom.id k) x → (∀ l, eval x (u l) = 0) → ∀ i, ∑ j, Y i j * x j = 0 := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact (mul_eq_zero.1 ((hY i x hx l).symm.trans (by rw [h, zero_mul]))).resolve_left (pow_ne_zero _ hl)
  have aux_sym_2778 : ∀ x, aux_sym_7508 (gen (aux_sym_6351 d F)) (RingHom.id k) x → (∀ l, eval x (u l) = x l ^ e) → ∀ i, ∑ j, Y i j * x j = x i := fun x hx h i => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    exact mul_left_cancel₀ (pow_ne_zero e hl) ((hY i x hx l).symm.trans (by rw [h]))
  obtain ⟨μ, hμ⟩ := sc (.of Y) fun f hf hd => aux_sym_3555 _ fun x hx => by
    have ev : eval x (aux_sym_47 (.of Y) f) = ∑ i, (∑ j, Y i j * x j) * eval x (pderiv i f) := by
      simp only [aux_sym_47, map_sum, map_mul, eval_C, eval_X, Matrix.of_apply, Finset.sum_mul, mul_assoc]
    refine ev.trans ?_
    rcases hs x hx with h | h
    · simp [aux_sym_3129 x hx h.2]
    · have := congrArg (eval x) hd.sum_X_mul_pderiv
      simpa [aux_sym_2778 x hx h, hI f hf x hx] using this
  have aux_sym_3184 : ∀ (x : Fin N → k) i, ∑ j, Y i j * x j = μ * x i := fun x i => by
    have : ∀ j, Y i j = (μ • (1 : Matrix (Fin N) (Fin N) k)) i j := fun j => congrFun (congrFun hμ i) j
    simp [this, Matrix.one_apply]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀.1
  have m0 : μ = 0 := (mul_eq_zero.1 ((aux_sym_3184 x₀ l).symm.trans (aux_sym_3129 x₀ h₀ u₀ l))).resolve_right hl
  have : aux_sym_407 d F = P := le_antisymm le fun p hp => aux_sym_3555 p fun x hx => (hs x hx).elim (fun h => h.1 p hp) fun h =>
    (hx.1 (funext fun i => (aux_sym_2778 x hx h i).symm.trans ((aux_sym_3184 x i).trans (by rw [m0, zero_mul]; rfl)))).elim
  exact this ▸ aux_sym_5409

theorem up (o : AuxStruct3) {K L : Type} [Field K] [Field L] (ψ : K →+* L) (F : aux_sym_6570 s N K) : aux_sym_407 d (map ψ F) = (aux_sym_407 d F).map (map ψ) := by
  letI := ψ.toAlgebra
  obtain ⟨⟨ε, -, hε⟩, -⟩ := o.aux_sym_6351 s N d
  have e : aux_sym_6351 d (map ψ F) = aux_sym_10091 ψ (aux_sym_6351 d F) := funext fun β => MvPolynomial.ext _ _ fun α => by rw [hε, aux_sym_10091, coeff_map, coeff_map, hε]
  rw [aux_sym_407, e, ((o.gen N K _ (aux_sym_6351 d F)).2.2.2 L ψ).1]
  exact (o.field N K L _).2.1
end aux_sym_7646.AuxNs6454

namespace aux_sym_7646
open AuxNs6454
theorem aux_lem_2229 : AuxStruct3 → auxDef_7465 := by
  intro o s N n d a b K _ _ F aux_sym_3431
  have st := o.sat N K (gen (aux_sym_6351 d F))
  refine ⟨fun f => ⟨fun h => st.2.2.1 _ (Ideal.span_mono ?_) h, fun h => st.2.1.le ((o.sat N K _).2.2.1 _ (Ideal.span_le.2 fun g hg => hg.1) h)⟩, fun k _ φ => ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨st.1 (Ideal.subset_span ⟨j, rfl⟩), aux_sym_3431.nice.1.1 j⟩
  · haveI : CharZero k := charZero_of_injective_ringHom φ.injective
    have g1 := ((o.fld_484 s N n d a b K F).2 k φ).2 aux_sym_3431
    have g2 := ((o.fld_484 s N n d a b k _).2 _ (algebraMap k (AlgebraicClosure k))).2 g1
    have s1 := o.sat N k (gen (aux_sym_6351 d (map φ F)))
    refine ⟨aux_sym_407 d (map φ F), ?_, fun f => ?_, fun f hf p => ?_⟩
    · have := aux_decl_50 o g2
      rw [up o] at this
      rw [← (o.field N k (AlgebraicClosure k) (aux_sym_407 d (map φ F))).1]
      exact Ideal.comap_isPrime _ _
    · rw [← up o]
      exact ⟨fun h => s1.2.1.ge h, fun h => s1.2.1.le h⟩
    · obtain ⟨c, rfl⟩ := aux_sym_378 p
      have := g1.nice.2.1 _ (algebraMap k (AlgebraicClosure k)) (fun i => algebraMap k _ (c i)) fun x hx => by
        have := ((s1.2.2.2.1 _ _ x).1.2 hx).2 _ hf
        simpa [eval₂_sum] using this
      exact Finset.sum_eq_zero fun i _ => by rw [(map_eq_zero _).1 (congrFun this i), map_zero, zero_mul]
  · obtain ⟨e, γ, h⟩ := aux_sym_3431.nice.1.2.2
    exact ⟨e, γ, (st.2.2.2.2.2.1 n a b e γ).2 h⟩
theorem aux_lem_32712 : AuxStruct3 → AuxStruct32 → auxDef_7465 := fun o _ => aux_lem_2229 o
end aux_sym_7646
