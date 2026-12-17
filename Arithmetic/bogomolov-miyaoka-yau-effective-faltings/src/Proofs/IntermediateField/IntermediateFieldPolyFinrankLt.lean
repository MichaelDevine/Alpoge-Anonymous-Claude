import Proofs.IntermediateField.IntermediateFieldPolyLocalRingDefs

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2047
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false
open scoped WithZero

theorem aux_lem_26162 {w : ℤᵐ⁰} (h : w ≠ 0) : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < w := by
  refine ⟨(WithZero.log w).natAbs + 1, ?_⟩
  conv_rhs => rw [← WithZero.exp_log h]
  rw [WithZero.exp_lt_exp]
  omega

theorem aux_le_lem_3357 (h : AuxNs1114) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [aux_sym_6047 k F]
    {t : F} (ht : Transcendental k t) {S : Set (aux_sym_360 k F)} (hS : S.Finite) (α : aux_sym_360 k F → F) (w : aux_sym_360 k F → ℤᵐ⁰)
    (hα : ∀ P ∈ S, P.1 t ≤ 1 ∧ P.1 (α P) ≤ 1 ∧ w P ≠ 0) :
    ∃ y, (∀ P : aux_sym_360 k F, P.1 t ≤ 1 → P.1 y ≤ 1) ∧ ∀ P ∈ S, P.1 (y - α P) < w P := by
  lift S to Finset (aux_sym_360 k F) using hS
  choose! n hn using fun P (hP : P ∈ S) => aux_lem_26162 (hα P hP).2.2
  set M : aux_sym_4569 k F := ∑ P ∈ S, Finsupp.single P (n P : ℤ) with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 (Int.natCast_nonneg _)
  have aux_sym_1090 (P) (hP : P ∈ S) : M P = n P := by
    simp [hM, Finsupp.finset_sum_apply, Finsupp.single_apply, hP]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * (aux_sym_2928 k F : ℤ) + M.degree ≤ r := ⟨_, Int.le_natAbs⟩
  have aux_sym_1531 (P : aux_sym_360 k F) (hP : P.1 t ≤ 1) : (r • (aux_sym_3308 k t)⁻) P = 0 := by
    have : (aux_sym_3308 k t)⁻ P = 0 := by
      change (-aux_sym_3308 k t ⊔ 0) P = 0
      simpa [aux_eq_lem_1001] using (P.aux_lem_29087 t).2 hP
    simp [this]
  have := aux_lem_9664 ht
  have p : (1 : ℤ) ≤ finrank k⟮t⟯ F := Int.ofNat_le.2 finrank_pos
  obtain ⟨y, h1, h2⟩ := (h k F).2 (r • (aux_sym_3308 k t)⁻) (r • (aux_sym_3308 k t)⁻ - M) (sub_le_self _ M0) (by
    rw [map_sub, map_nsmul, finrank_eq_lem_58 ht, nsmul_eq_mul]; nlinarith) (fun P => if P ∈ S then α P else 0) (fun P => by
    by_cases hP : P ∈ S
    · simpa [hP, aux_sym_1531 P (hα P hP).1, -Finsupp.coe_nsmul] using (hα P hP).2.1
    · simp [hP])
  refine ⟨y, fun P hP => by simpa [aux_sym_1531 P hP, -Finsupp.coe_nsmul] using exp_iff_lem_10.1 h1 P, fun P hP => ?_⟩
  have hP' : P ∈ S := hP
  have := h2 P
  rw [Finsupp.sub_apply, aux_sym_1531 P (hα P hP).1, aux_sym_1090 P hP, zero_sub, Pi.sub_apply, if_pos hP', P.1.map_sub_swap] at this
  exact this.trans_lt (hn P hP)

theorem aux_eq_lem_8218 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F] (P : aux_sym_360 k F) {x y : F}
    (hy : P.1 y ≤ 1) (h : P.1 (x - y) < 1) : P.ev x = P.ev y := P.aux_sym_4299 (by
  simpa using P.1.map_add_lt h (P.aux_lem_12156 hy))

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K} [H : aux_sym_190 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AuxNs364 L W} {V : AuxNs5 L W}
  {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

theorem aux_sym_3864 {S : Set (AuxNs364 L W)} (hS : S.Finite) (α : ∀ b : AuxNs364 L W, b.1.auxDef_206) (w : AuxNs364 L W → ℤᵐ⁰)
    (hα : ∀ b, b.1 ∈ aux_decl_481 W f → f ∈ b.ring → b.2.1 (α b) ≤ 1 ∧ w b ≠ 0)
    (glue : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.aux_decl_367 f = b'.aux_decl_367 f → b.2.ev (α b) = b'.2.ev (α b')) :
    ∃ x ∈ aux_sym_2147 W.toSubring f, ∀ b ∈ S, b.1 ∈ aux_decl_481 W f → f ∈ b.ring → b.2.1 (b.1.aux_sym_27 x - α b) < w b := by
  have key (V : AuxNs5 L W) : ∃ y : V.auxDef_206, V ∈ aux_decl_481 W f → (∀ P : aux_sym_360 (ResidueField W) V.auxDef_206, P.1 (V.aux_sym_27 f) ≤ 1 → P.1 y ≤ 1) ∧
      ∀ P, (⟨V, P⟩ : AuxNs364 L W) ∈ S ∪ ν.N → f ∈ AuxNs364.ring ⟨V, P⟩ → P.1 (y - α ⟨V, P⟩) < min (w ⟨V, P⟩) 1 := by
    by_cases hV : V ∈ aux_decl_481 W f
    · obtain ⟨y, h1, h2⟩ := aux_le_lem_3357 H.h.aux_sym_5969 (aux_lem_20501 hV)
        (S := {P | (⟨V, P⟩ : AuxNs364 L W) ∈ S ∪ ν.N ∧ f ∈ AuxNs364.ring ⟨V, P⟩})
        (((hS.union ν.N.finite_toSet).preimage sigma_mk_injective.injOn).subset fun _ h => h.1) (fun P => α ⟨V, P⟩)
        (fun P => min (w ⟨V, P⟩) 1) fun P hP => ⟨(aux_lem_23645.1 hP.2).2, (hα ⟨V, P⟩ hV hP.2).1,
          (lt_min (zero_lt_iff.2 (hα ⟨V, P⟩ hV hP.2).2) zero_lt_one).ne'⟩
      exact ⟨y, fun _ => ⟨h1, fun P a b => h2 P ⟨a, b⟩⟩⟩
    · exact ⟨0, fun c => (hV c).elim⟩
  choose y hy using key
  have ev (b) (hb : b ∈ ν.N) (h : f ∈ b.ring) : b.2.ev (y b.1) = b.2.ev (α b) := aux_eq_lem_8218 _ (hα b (ν.on b hb) h).1
    (((hy b.1 (ν.on b hb)).2 b.2 (.inr hb) h).trans_le (min_le_right _ _))
  obtain ⟨x, hx, e⟩ := (H.h.aux_sym_1139 K L W H.rat f m Q ν).1 y (fun b hb h => (hy b.1 hb).1 _ (aux_lem_23645.1 h).2)
    fun b hb b' hb' h e => by
      rw [ev b hb h, ev b' hb' (aux_mem_lem_1986 ν.tr (aux_lem_11360 b) (aux_lem_11360 b') e h), glue b hb b' hb' h e]
  exact ⟨x, hx, fun b hb hc h => e _ hc ▸ ((hy b.1 hc).2 b.2 (.inl hb) h).trans_le (min_le_left _ _)⟩

theorem alg_hom_mem_lem_58 (a : W) : f - algebraMap K L a ∈ aux_sym_2147 W.toSubring f := sub_mem aux_sym_5117 (alg_hom_mem_lem_15 a.2)

theorem alg_hom_ne_zero_lem_5 (hV : V ∈ aux_decl_481 W f) (a : W) : V.aux_sym_27 (f - algebraMap K L a) ≠ 0 :=
  V.aux_iff_lem_786.2 ((aux_sym_85.2 (sub_mem hV.1 ((V.above _).2 a.2))).antisymm (hV.2 a))

theorem aux_mem_lem_1699 {a : W} (h : b.ring.valuation (f - algebraMap K L a) < 1) : f ∈ b.ring := by
  simpa using add_mem (aux_sym_85.1 h.le) (((aux_lem_11360 b) _).2 a.2)

theorem aux_lem_7396 (hf : Transcendental K f) (a : W) :
    {b : AuxNs364 L W | b.1 ∈ aux_decl_481 W f ∧ b.ring.valuation (f - algebraMap K L a) < 1}.Finite := by
  refine ((aux_lem_2632 (W := W) hf).biUnion fun V hV => (aux_lem_573 (k := ResidueField W) (alg_hom_ne_zero_lem_5 hV a)).image
    (Sigma.mk V)).subset fun b hb => Set.mem_biUnion hb.1 ⟨b.2, (aux_iff_lem_666.1 hb.2).2.ne, rfl⟩

include ν in
theorem aux_sym_3186 (a : W) (hy : y ∈ aux_sym_2147 W.toSubring f) (h : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f →
    b.ring.valuation (f - algebraMap K L a) < 1 → b.2.1 (b.1.aux_sym_27 y) < b.2.1 (b.1.aux_sym_27 (f - algebraMap K L a))) :
    ∃ u ∈ aux_sym_2147 W.toSubring f, ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ aux_sym_2147 W.toSubring f,
      y = (f - algebraMap K L a) * u + algebraMap K L μ * r := by
  have ht := alg_hom_mem_lem_58 (f := f) a
  set t := f - algebraMap K L a
  have lt (b : AuxNs364 L W) (hb : b.1 ∈ aux_decl_481 W f) (c : b.ring.valuation t < 1) :
      b.2.1 (b.1.aux_sym_27 y / b.1.aux_sym_27 t) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_le.trans_lt (h b hb c))]; exact h b hb c
  have eq (b : AuxNs364 L W) (hb : b.1 ∈ aux_decl_481 W f) (hr : f ∈ b.ring) (c : ¬ b.ring.valuation t < 1) :
      b.2.1 (b.1.aux_sym_27 t) = 1 := (aux_le_lem_10284 ν.tr hr ht).antisymm (not_lt.1 fun e => c (aux_iff_lem_666.2 ⟨aux_lem_2089 ν.tr hb ht, e⟩))
  obtain ⟨u, hu, e⟩ := (H.h.aux_sym_1139 K L W H.rat f m Q ν).1 (fun V => V.aux_sym_27 y / V.aux_sym_27 t) (fun b hb hr => by
    by_cases c : b.ring.valuation t < 1
    · exact (lt b hb c).le
    · rw [map_div₀, eq b hb hr c, div_one]; exact aux_le_lem_10284 ν.tr hr hy) fun b hb b' hb' hr e => by
    by_cases c : b.ring.valuation t < 1
    · have h1 := lt b (ν.on b hb) c
      have h2 := lt b' (ν.on b' hb') (aux_lt_lem_761 ν.tr (aux_lem_11360 b) (aux_lem_11360 b') e
        (aux_le_lem_583 ν.tr (aux_lem_11360 b) hr ht) c)
      rw [(b.2.aux_iff_lem_914 h1.le).2 h1, (b'.2.aux_iff_lem_914 h2.le).2 h2]
    · exact aux_lem_4192 ν.tr hr e hy ht (eq b (ν.on b hb) hr c)
  obtain ⟨μ, hμ, r, hr, e'⟩ := aux_lem_6606 ν.tr (sub_mem hy (mul_mem ht hu)) fun V hV => by
    rw [V.aux_eq_lem_5028 (aux_lem_2089 ν.tr hV hy) (aux_lem_2089 ν.tr hV (mul_mem ht hu)), V.aux_sym_6601 (aux_lem_2089 ν.tr hV ht) (aux_lem_2089 ν.tr hV hu),
      e V hV, mul_div_cancel₀ _ (alg_hom_ne_zero_lem_5 hV a), sub_self]
  exact ⟨u, hu, μ, hμ, r, hr, by rw [← e']; ring⟩

end aux_sym_5167.AuxNs99.AuxNs2047
