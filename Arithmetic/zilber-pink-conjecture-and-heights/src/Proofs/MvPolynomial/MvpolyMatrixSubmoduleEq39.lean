import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff4
import Proofs.MvPolynomial.MvpolyMatrixComplexEqZero3
import Proofs.MvPolynomial.MvpolyMatrixFinrank20
import Proofs.MvPolynomial.MvpolyMatrixTraceLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem aux_eq_lem_3441 {g₁ r₁ : ℕ} {T : aux_sym_3628 (g₁ + g + (r₁ + r))} (h : T.IsSymm)
    (o : ∀ i j, T (aux_sym_6586 g₁ r₁ g r (.inl i)) (aux_sym_6586 g₁ r₁ g r (.inr j)) = 0) : T = aux_sym_2836 (T.submatrix
      (aux_sym_6586 g₁ r₁ g r ∘ .inl) (aux_sym_6586 g₁ r₁ g r ∘ .inl)) (T.submatrix (aux_sym_6586 g₁ r₁ g r ∘ .inr) (aux_sym_6586 g₁ r₁ g r ∘ .inr)) := by
  have o' := fun i j => (h.apply _ _).trans (o i j)
  ext i j
  obtain ⟨i | i, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective j <;>
    simp [o, o', aux_sym_2836]
theorem of_complex_lem_872 {g₁ r₁ : ℕ} {κ : Type} {d : ℂ → κ → ℂ} {U : ℂ → aux_sym_3628 (g + r)} {Δ : aux_sym_3628 (g + r)} (h : auxDef_7023 d U Δ)
    (s : aux_sym_3628 (g₁ + r₁)) : auxDef_7023 d (fun t => aux_sym_2836 s (U t)) (aux_sym_2836 0 Δ) := fun P hP => by
  choose q hq using fun x => show ∃ q : MvPolynomial (κ ⊕ AuxNs119 (g + r)) ℂ, ∀ t T, eval (Sum.elim (d t) (aux_sym_261 T)) q =
      Sum.elim (d t) (aux_sym_261 (aux_sym_2836 s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (aux_sym_6586 g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [aux_sym_2836, aux_sym_261]⟩, ⟨0, by simp [aux_sym_2836, aux_sym_261]⟩, ⟨0, by simp [aux_sym_2836, aux_sym_261]⟩,
      ⟨X (.inr (i, j)), by simp [aux_sym_2836, aux_sym_261]⟩]
  simpa only [eval_eq_lem_132, hq, eq_of_complex_lem_81] using h (bind₁ q P) fun t ht => by simpa only [eval_eq_lem_132, hq] using hP t ht
theorem submodule_complex_le_lem_5 {n : ℕ} (𝔥 : Lie n) (T : aux_sym_3628 n) :
    Submodule.span ℂ ((fun A : AuxNs196 n ℂ => aux_sym_9036 T * A * aux_sym_1179 T) '' aux_sym_13 𝔥) ≤ aux_sym_5617 𝔥 T := by
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun A hA => ?_)
  induction hA using Submodule.span_induction with
  | mem x hx => exact hx.elim fun A h => Submodule.subset_span ⟨A, h.1, h.2 ▸ rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [Matrix.mul_add, Matrix.add_mul] using add_mem hx hy
  | smul t x _ hx => simpa using Submodule.smul_mem _ t hx
theorem mem_of_finset_eval_lem (b : aux_sym_10213) {M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hg : aux_sym_8606 g M c₀ 𝒯) {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲}
    {V : Set (aux_sym_3628 (g + r))} (hV : F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V) {Z : aux_sym_4509 g r M 𝔲} {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r)
    (h : ∀ P k, P.IsHomogeneous k → (∀ T ∈ V ∩ Z.Z, eval (co M T) P = 0) → eval (co M T) P = 0) : T ∈ V ∩ Z.Z := by
  obtain ⟨𝓕, u1, aux_sym_8753⟩ := ((((b.aux_sym_10487 g r M _ _ hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).1
  refine ⟨aux_sym_8753.ge ⟨hT, fun f hf => ?_⟩, hT, funext fun i => ?_⟩
  · obtain ⟨n, P, aux_sym_10939, -, rfl⟩ := u1 hf
    exact h P n aux_sym_10939 fun T hT => (aux_sym_8753.le hT.1).2 _ hf
  · have := h _ _ ((isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)) fun T hT => by
      rw [map_sub, ← aux_eq_lem_481, ← aux_eq_lem_481, hT.2.2, sub_self]
    rwa [map_sub, ← aux_eq_lem_481, ← aux_eq_lem_481, sub_eq_zero] at this

theorem complex_dist_le_lem_7 (G : AuxStruct184) (l : aux_sym_3875) (k : aux_sym_6675) (b : aux_sym_10213) {M : ℕ} (M0 : 0 < M) {c₀ : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hg : aux_sym_8606 g M c₀ 𝒯) {𝔲 : Sub r} {D : AuxNs462 g r M 𝔲} (ha : D.aux_sym_9507) {V : Set (aux_sym_3628 (g + r))}
    (hV : F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V) (Z : aux_sym_4509 g r M 𝔲) (g₁ r₁ : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (μ μ' : ℕ) :
    ∃ C : ℝ, ∀ s : aux_sym_3628 (g₁ + r₁), auxDef_12497 c s → ∀ (k N : ℕ) (S : Finset (aux_sym_3628 (g + r))), 1 ≤ N →
      (∀ p ∈ S, auxDef_12497 c p ∧ p ∈ V ∩ Z.Z ∧ D.aux_sym_3558 (D.aux_sym_251 p) = k ∧ ∃ 𝔥, aux_sym_7570 𝔥 (aux_sym_2836 s p) ∧ aux_sym_1601 𝔥 N ∧ aux_sym_5170 (aux_sym_13 𝔥) (aux_sym_2836 s p) = μ ∧
        aux_sym_10299 (aux_sym_13 𝔥) (aux_sym_2836 s p) = μ' ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_7570 𝔥 (aux_sym_2836 s T) → T ∈ D.aux_sym_251 p) → C * (N : ℝ) ^ ε < S.card →
      ∃ T : ℂ → aux_sym_3628 (g + r), T 0 ∈ S ∧ complexDistDef_15 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
        ∀ 𝔩, aux_sym_5787 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ aux_sym_179 𝔩 (T 0)) → mvpolyComplexDistDef_12 (1 + aux_sym_5355 (𝔩 ⊓ aux_sym_2974 𝔲 (T 0)) (T 0)) (aux_sym_6188 T) := by
  classical
  obtain ⟨M', δ, β, _, m0, hf⟩ := aux_sym_2835 b M0 (b.aux_sym_9596 g r M _ _ hg) (W := V ∩ Z.Z) (fun _ h => h.2.1) g₁ r₁
  obtain ⟨L, _, R, hR⟩ := aux_decl_135 k (g₁ + g + (r₁ + r)) μ μ' (aux_sym_6975 (g₁ + g + (r₁ + r)) × aux_sym_6975 (g₁ + g + (r₁ + r)))
  obtain ⟨δ', hδ⟩ := Finite.exists_le fun i => (R i).totalDegree
  obtain ⟨e, ms⟩ := l.fld_1740 (g₁ + g) (r₁ + r) c hc
  obtain ⟨rk, C₁, aux_sym_10648⟩ := (l.fld_315 (g₁ + g) (r₁ + r)).imp_right (· c hc)
  obtain ⟨C, aux_sym_1771⟩ := b.fld_1422 (g₁ + g) (r₁ + r) M' (δ + δ' + 1) c (ε / (e + 1 : ℕ)) ((aux_sym_6975 (g₁ + g + (r₁ + r)) ×
    aux_sym_6975 (g₁ + g + (r₁ + r))) × aux_sym_6975 (g₁ + g + (r₁ + r)) × aux_sym_6975 (g₁ + g + (r₁ + r))) (L ⊕ Fin (g₁ + r₁) × Fin (g + r))
    ((aux_sym_6975 (g₁ + g + (r₁ + r)) × aux_sym_6975 (g₁ + g + (r₁ + r))) ⊕ Fin (g₁ + r₁) × Fin (g + r)) β m0 hc (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (g₁ + g + (r₁ + r) : ℕ) + (g₁ + g + (r₁ + r) : ℕ) := ⟨_, rfl⟩
  refine ⟨C * ((B * B * |C₁| + 1) * 3 ^ (e + 1)) ^ (ε / (e + 1 : ℕ)), fun s hs k N S aux_sym_10678 hS hC => ?_⟩
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := hf s hs.1
  have red := fun p hp => ((l.fld_172 g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1
  choose! 𝔥 a1 a2 a3 aux_sym_6438 aux_sym_6135 using fun p hp => (hS p hp).2.2.2
  choose! H Λ aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ : ∃ Y : ℝ, 1 ≤ Y ∧ (∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ Y) ∧ Y = 3 ^ (e + 1) * N ^ (e + 1) := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 aux_sym_10678
    rw [← mul_pow]
    exact ⟨_, one_le_pow₀ (by linarith), fun z h => le_trans (by exact_mod_cast h) ((pow_le_pow_left₀ (by positivity)
      (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans (pow_le_pow_right₀ (by linarith) e.le_succ)), rfl⟩
  have aux_sym_9215 : Y ≤ (B * B * |C₁| + 1) * Y := le_mul_of_one_le_left (by linarith)
    (le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)))
  let σ := aux_sym_6586 g₁ r₁ g r
  have pr : ∀ p, (aux_sym_2836 s p).submatrix (σ ∘ .inr) (σ ∘ .inr) = p := fun p => by ext i j; simp [aux_sym_2836, σ]
  have off : ∀ p i j, aux_sym_261 (aux_sym_2836 s p) (σ (.inl i), σ (.inr j)) = 0 := fun p i j => by simp [aux_sym_2836, σ, aux_sym_261]
  have dt : ∀ p ∈ S, aux_sym_10990 (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = aux_sym_13 (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (aux_sym_6691 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (aux_sym_261 (aux_sym_2836 s p))) (R i) = 0) →
      aux_sym_7570 (𝔥 p') (aux_sym_2836 s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', aux_sym_6438 p' hp']; exact (hR' p' hp' _).1.1 h)
  obtain ⟨_, h1, _, h2, T, d, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, ⟨t₀, aux_sym_6327, aux_sym_6317⟩, aux_sym_4986⟩ := aux_sym_1771 _ (S.image (aux_sym_2836 s))
    (fun P x => H (P.submatrix (σ ∘ .inr) (σ ∘ .inr)) x.1 x.2.1 x.2.2) f
    (Sum.elim R fun x => X (.inr (σ (.inl x.1), σ (.inr x.2)))) (aux_sym_2778.trans aux_sym_9215) (fun i => (f1 i).trans (by omega))
    (Sum.rec (fun i => (hδ i).trans (by omega)) fun _ => (totalDegree_X _).trans_le (by omega))
    (Finset.forall_mem_image.2 fun p hp => by
      simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, off, implies_true, and_true]
      exact ⟨red p hp, f2 p (hS p hp).2.1, (hR' p hp _).1.2 ⟨(a3 p hp).le, (aux_sym_6438 p hp).le⟩,
        fun x => (y2 _ (aux_sym_8407 p hp _ _ _).1).trans aux_sym_9215⟩)
    (Finset.forall_mem_image.2 fun p' hp' => ⟨Sum.elim (fun x j => Λ p' x (.inr j.2) (.inl j.1))
      fun x => Pi.single (σ (.inl x.1), σ (.inr x.2)) 1, by
        simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, trace_complex_eq_lem_7, Pi.single_apply, Int.cast_ite, Int.cast_one,
          Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, (hR' p' hp' _).1]
        refine ⟨⟨fun x j => (y2 _ (aux_sym_8407 p' hp' _ _ _).2).trans aux_sym_9215, fun x j => by split_ifs <;> simp <;> linarith⟩,
          fun Δ T _ _ h h' => ⟨?_, fun x => (congrArg₂ (· + ·) (h'.2 x) (h.2 x)).trans (add_zero _)⟩,
          Finset.forall_mem_image.2 fun p hp h => ⟨fun x => ?_, fun x => by rw [off, norm_zero]; linarith⟩⟩
        · obtain ⟨a, b⟩ := (rk _ _ (a1 p' hp')).2.1 T Δ ((aux_sym_5404 p' hp' _).2 h.1)
          rw [a, b]
          exact h'.1
        obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := aux_sym_10648 _ _ (red p hp) (ad p hp p' hp' ((hR' p' hp' _).1.2 h.1))
        have := aux_lem_12023 (Y := fromBlocks 0 (aux_sym_2836 s p) 0 0 - W) (fun i j => y2 _ (aux_sym_8407 p' hp' x i j).2)
          fun i j => (aux_sym_2416 i j).trans (le_abs_self _)
        rw [Matrix.mul_sub, trace_sub, (aux_sym_5404 p' hp' W).1 aux_sym_3055 x, sub_zero, ← hB] at this
        linarith⟩) (by
      rw [Finset.card_image_of_injective (f := aux_sym_2836 s) _ fun p q e => by rw [← pr p, e, pr], h_step_28263, ← mul_assoc _ _ (_ ^ _),
        Real.mul_rpow (mul_nonneg (add_nonneg (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)) zero_le_one) (by positivity))
          (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg, mul_div_cancel₀ _ (by positivity),
        ← mul_assoc]
      exact hC)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 h1) (Finset.mem_image.1 h2)
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  clear aux_sym_1771 ms aux_sym_10648 hC f1 f2 hf hδ aux_sym_8407 aux_sym_5404 y2 aux_sym_9215 h1 h2
  simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, Prod.forall] at aux_sym_10046 aux_sym_4986
  obtain ⟨U', U, h_step_33458, aux_sym_6133, aux_sym_7310, rfl, d1⟩ : ∃ U' U, aux_sym_8435 (aux_sym_6188 U') ∧ aux_sym_8435 (aux_sym_6188 U) ∧ U' 0 = s ∧ U 0 = p ∧
      ∀ t ∈ ball (0 : ℂ) 1, T t = aux_sym_2836 (U' t) (U t) :=
    ⟨fun t => (T t).submatrix (σ ∘ .inl) (σ ∘ .inl), fun t => (T t).submatrix (σ ∘ .inr) (σ ∘ .inr), fun x => c1.1 (_, _),
      fun x => c1.1 (_, _), by ext i j; simp [aux_sym_10146, aux_sym_2836, σ], by ext i j; simp [aux_sym_10146, aux_sym_2836, σ],
      fun t ht => aux_eq_lem_3441 (c1.2 t ht).1 (aux_sym_4986 t ht).2.2⟩
  have d2 := fun t ht => ((l.fld_172 g₁ r₁ g r).1 (U' t) (U t)).1.1 (by rw [← d1 t ht]; exact c1.2 t ht)
  have d3 := fun t ht => aux_sym_2616 _ (d2 t ht).1 _ (d2 t ht).2 (by rw [← d1 t ht]; exact (aux_sym_4986 t ht).1)
  replace d1 : ∀ t ∈ ball (0 : ℂ) 1, T t = aux_sym_2836 s (U t) := fun t ht => by
    rw [d1 t ht, complex_dist_eq_lem_5 h_step_33458 (fun t ht => (d3 t ht).1) t ht, aux_sym_7310]
  refine ⟨U, hp, ⟨aux_sym_6133, fun t ht => (d2 t ht).2⟩, fun t ht => mem_of_finset_eval_lem b hg hV (d2 t ht).2 (d3 t ht).2,
    ⟨t₀, aux_sym_6327, fun h => aux_sym_6317 (by rw [d1 t₀ aux_sym_6327, h])⟩, fun 𝔩 e1 e2 => finrank_complex_of_submodule_lem_2 G c2 aux_sym_6133 aux_sym_4544 (U := aux_sym_5617 (𝔩 ⊓ aux_sym_2974 𝔲 (U 0)) (U 0))
      fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← aux_sym_10046, ← aux_sym_10146]; exact (aux_sym_4986 0 z0).2.1 i
  obtain ⟨𝔨, g2, aux_sym_8244, aux_sym_10718⟩ := (l.fld_172 g₁ r₁ g r).2.2.1 _ _ _ g1
  have aux_sym_1654 := AuxNs462.finrank_eq_lem_9 l ha (hS _ hp).1.1
  have aux_sym_4651 := AuxNs462.finrank_eq_lem_9 l ha (hS _ hp').1.1
  rw [(hS _ hp).2.2.1] at aux_sym_1654
  rw [(hS _ hp').2.2.1] at aux_sym_4651
  rw [((l.fld_256 g r _ _ e1).2.2.2.1 _ ((((l.fld_1691 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.aux_sym_9307 l)).2.2.1]
  refine ⟨mem_of_complex_dist_lem_3 l h e1 e2, aux_le_lem_7628 G l D g2 (hS _ hp').1.1 (fun T hT => aux_sym_6135 p' hp' T hT.1 (aux_sym_8244.le hT)) (aux_sym_4651.symm.trans aux_sym_1654)
    ((aux_sym_10718 Δ).2 (submodule_complex_le_lem_5 _ _ ?_))⟩
  obtain ⟨aux_sym_5336, -, aux_sym_5555, aux_sym_3657⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((aux_sym_5336 _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (aux_sym_2836 0 Δ) (fun i => by
      rw [← aux_sym_10046]
      exact of_complex_lem_872 h s (R i) fun t ht => by simpa only [← d1 t ht] using (aux_sym_4986 t ht).2.1 i) _ g1.2.2 aux_sym_5555
  rwa [aux_sym_3657, Submodule.smul_mem_iff _ (by simp)] at this
end N
end aux_sym_2832
