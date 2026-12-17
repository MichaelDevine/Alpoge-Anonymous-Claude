import Proofs.MvPolynomial.MvpolyComplexFinset2
import Proofs.MvPolynomial.MvpolyPolyMatrix7
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly43
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly54

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.Q
open MvPolynomial aux_sym_9078 aux_sym_9078.aux_sym_3096 Finset

theorem eq_zero_of_ring_hom_alg_hom_lem_2 {A B F : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [CommRing F] (ψ : B →+* F)
    (h : Function.Injective (ψ.comp (algebraMap A B))) {b : B} (hb : IsAlgebraic A b) (h0 : ψ b = 0) : b = 0 := by
  by_contra aux_sym_3389
  obtain ⟨p, p0, hp⟩ := hb
  obtain ⟨q, e, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 0
  rw [e, map_mul, map_pow, map_zero, sub_zero, Polynomial.aeval_X, mul_eq_zero, or_iff_right (pow_ne_zero _ aux_sym_3389),
    ← Polynomial.X_mul_divX_add q, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hp
  have := congrArg ψ hp
  rw [map_add, map_mul, h0, zero_mul, zero_add, map_zero ψ] at this
  rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
  exact hq (h (this.trans (map_zero (ψ.comp (algebraMap A B))).symm))

theorem aeval_eq_zero_of_mvpoly_ring_hom_lem {κ ι B : Type} [CommRing B] [IsDomain B] (ψ : B →+* ℂ) (ξ : κ → B) (j : ι → κ)
    (hi : AlgebraicIndependent ℚ fun i => ψ (ξ (j i)))
    (h : ∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ aeval (fun o => ξ (o.elim i j)) P = 0)
    (f : MvPolynomial κ ℤ) (hf : ψ (aeval ξ f) = 0) : aeval ξ f = 0 := by
  letI : Algebra (MvPolynomial ι ℤ) B := (aeval fun i => ξ (j i) : _ →ₐ[ℤ] B).toRingHom.toAlgebra
  have am : ∀ p, algebraMap (MvPolynomial ι ℤ) B p = aeval (fun i => ξ (j i)) p := fun _ => rfl
  have inj : Function.Injective (ψ.comp (algebraMap (MvPolynomial ι ℤ) B)) := by
    convert aux_injective_lem_138 hi using 2
    exact MvPolynomial.ringHom_ext (fun a => by simp) fun i => by simp [am, aux_sym_1037]
  refine eq_zero_of_ring_hom_alg_hom_lem_2 ψ inj ?_ hf
  have al : ∀ i, IsAlgebraic (MvPolynomial ι ℤ) (ξ i) := fun i => by
    obtain ⟨P, P0, hP⟩ := h i
    refine ⟨optionEquivLeft ℤ ι P, (map_ne_zero_iff _ (optionEquivLeft ℤ ι).injective).2 P0, Eq.trans ?_ hP⟩
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (Polynomial.aeval (ξ i)).toRingHom.comp (optionEquivLeft ℤ ι).toAlgHom.toRingHom)
      (g := (aeval (fun o : Option ι => ξ (o.elim i j)) : _ →ₐ[ℤ] B).toRingHom) (fun a => by simp)
      fun o => by cases o <;> simp [am]) P
  clear hf
  induction f using MvPolynomial.induction_on with
  | C a => simpa using isAlgebraic_int (R := MvPolynomial ι ℤ) (A := B) a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (al i)

theorem of_mvpoly_lem_159 {σ : Type} {d L : ℕ} {p : MvPolynomial σ ℤ} (h : aux_sym_7322.aux_sym_1601 d L p) : aux_sym_4958 p d L := fun t ρ h1 h2 => by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity)))
  rw [aux_sym_7322.aux_sym_272, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [aeval_monomial, norm_mul, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs, Finsupp.prod, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ ∏ i ∈ m.support, ρ ^ m i := by
        simp only [norm_pow]
        gcongr with i
        exact h2 i
    _ ≤ ρ ^ d := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ h1 ((le_totalDegree hm).trans h.1)

theorem aux_lem_6595 {σ : Type} {l : MvPolynomial σ ℤ} (hl : l ∈ Submodule.span ℤ (Set.range X)) {A : Type} [CommRing A]
    (c : A) (y z : σ → A) : aeval (fun i => c * y i - z i) l = c * aeval y l - aeval z l := by
  induction hl using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; simp
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | smul n a _ ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]; simp only [zsmul_eq_mul]; ring

theorem aux_sym_23 (h0 : auxDef_6) (h3 : aux_sym_5587) {m r X Z N : ℕ} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {S : Fin m → ℂ}
    {T : Fin r → L} {ξ : Fin m → L} {ev : aux_sym_4464 T →+* ℂ} (aux_sym_5355 : AuxNs400 S X Z T ξ ev N) (hX : 2 ≤ X) (x : Fin m → ℂ)
    (hx : ∀ f : MvPolynomial (Fin m) ℤ, aux_sym_4958 f (9 * X ^ 3) (2 ^ (9 * X ^ 3)) → aeval ξ f = 0 → aeval x f = 0)
    (f : MvPolynomial (Fin m) ℤ) (hf : aeval ξ f = 0) : aeval x f = 0 := by
  classical
  by_contra hfx
  choose G aux_sym_10825 G2 using aux_sym_5355.poly
  obtain ⟨φ, hφ⟩ := (h0 _ L T aux_sym_5355.basis ℂ).1 fun i => aeval x (G i)
  have aux_sym_3759 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_5355.pos.ne'
  have aux_sym_10678 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_5355.pos.ne'
  have := aux_sym_5355.basis.isAlgebraic_field
  let aux_sym_2706 := IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)
  have : FiniteDimensional (AuxNs187 T) aux_sym_2706 :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have mem : ∀ i, ξ i ∈ aux_sym_2706 := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have aux_sym_6480 : ∀ (g : L ≃ₐ[AuxNs187 T] L) i, g (ξ i) ∈ aux_sym_4464 T := fun g i => by
    have := mul_mem (aux_mem_lem_207 T (N : ℚ)⁻¹) ((aux_sym_5355.hs i).aux_decl_416 g).aux_sym_6480
    rwa [map_mul, map_natCast, Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ aux_sym_3759] at this
  have ga : ∀ (g : L ≃ₐ[AuxNs187 T] L) (p : MvPolynomial (Fin m) ℤ), g (aeval ξ p) = aeval (fun i => g (ξ i)) p :=
    fun g p => RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (g : L →+* L).comp (aeval ξ : _ →ₐ[ℤ] L).toRingHom) (g := (aeval (fun i => g (ξ i)) : _ →ₐ[ℤ] L).toRingHom)
      (fun a => by simp) fun i => by simp) p
  let pt : (aux_sym_2706 →ₐ[AuxNs187 T] L) → Fin m → ℂ := fun e i => val φ (e ⟨ξ i, mem i⟩)
  obtain ⟨l, l1, aux_sym_1247, aux_sym_2187⟩ := aux_sym_7322.aux_lem_8004 (d := 1) (L := 1) (𝓔 := Set.range MvPolynomial.X)
    (by rintro _ ⟨i, rfl⟩; exact aux_sym_7322.aux_sym_1601.X i) (fun (e : {e // aeval (pt e) f = 0}) i => 1 * x i - pt e i)
    (fun e => by
      by_contra hh
      push Not at hh
      refine hfx (Eq.trans (congrArg (fun y => aeval y f) (funext fun i => ?_)) e.2)
      simpa [sub_eq_zero] using hh _ ⟨i, rfl⟩) univ
  have hc : (univ : Finset {e // aeval (pt e) f = 0}).card ≤ X :=
    (Fintype.card_subtype_le _).trans ((AlgHom.card (AuxNs187 T) aux_sym_2706 L).le.trans aux_sym_5355.rank)
  have aux_sym_8729 : (X : ℝ) ≤ 2 ^ X := by exact_mod_cast Nat.lt_two_pow_self.le
  have aux_sym_3055 : (1 : ℝ) ≤ 2 ^ X := one_le_pow₀ one_le_two
  have aux_sym_3490 : aux_sym_4958 l 1 ((2 ^ X) ^ 2) := (of_mvpoly_lem_159 aux_sym_1247).mono le_rfl (by
    rw [mul_one, Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.2 hc).trans aux_sym_8729) 2)
  have z0 : ∀ {A : Type} [CommRing A], aeval (fun _ => (0 : A)) l = 0 := fun {A} _ => by
    simpa using aux_lem_6595 l1 (1 : A) (fun _ => 0) fun _ => 0
  have aux_sym_10896 : aeval (fun i => (N : L) * ξ i) l = N * aeval ξ l := by
    have := aux_lem_6595 l1 (N : L) ξ fun _ => 0
    rwa [z0, sub_zero, funext fun i => sub_zero ((N : L) * ξ i)] at this
  have ha : aux_sym_4240 T (N * aeval ξ l) X ((2 ^ X) ^ 3) := aux_sym_10896 ▸ (aux_sym_4240.comp aux_sym_3490 aux_sym_3055 aux_sym_5355.hs).mono (by omega) (le_of_eq (by ring))
  set a := (N : L) * aeval ξ l with h_step_39045
  have h_step_42480 : a ∈ aux_sym_2706 := mul_mem (natCast_mem _ _) (aux_sym_8037 aux_sym_2706 mem l)
  have hd : aux_sym_377 T a ≤ X := by
    have := minpoly.natDegree_le (A := AuxNs187 T) (⟨a, h_step_42480⟩ : aux_sym_2706)
    rw [IntermediateField.minpoly_eq] at this
    exact this.trans aux_sym_5355.rank
  obtain ⟨p, p1, p2, aux_sym_838, aux_sym_2364⟩ := h3 _ L T aux_sym_5355.basis a ha.1
  have aux_sym_5830 : ∀ {A : Type} [CommRing A] (y : Fin m → A), aeval y (∑ k ∈ range (aux_sym_377 T a + 1),
      aeval G (p.coeff k) * (C (N : ℤ) * l) ^ k) = ∑ k ∈ range (aux_sym_377 T a + 1),
        aeval (fun i => aeval y (G i)) (p.coeff k) * (N * aeval y l) ^ k := fun y => by
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, map_mul, ← AlgHom.comp_apply, comp_aeval]; simp
  have nd : (p.map (aux_sym_1037 T)).natDegree = aux_sym_377 T a := (p1.natDegree_map _).trans p2
  have co : ∀ k, (p.map (aux_sym_1037 T)).coeff k = aeval T (p.coeff k) := fun k => Polynomial.coeff_map _ _
  have key := hx (∑ k ∈ range (aux_sym_377 T a + 1), aeval G (p.coeff k) * (C (N : ℤ) * l) ^ k) (by
      have n1 : aux_sym_4958 (C (N : ℤ) * l) 1 ((2 ^ X) ^ 3) := ((aux_sym_4958.C (N : ℤ)).mul aux_sym_3490).mono le_rfl (by
        rw [pow_succ' _ 2, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_5355.le) (by positivity))
      have two : (2 : ℝ) ≤ 2 ^ X := le_self_pow₀ one_le_two (by omega)
      refine (aux_sym_4958.aux_sym_39 _ (D := X * X * X + X) (B := (2 ^ X) ^ (4 * X) * (2 ^ X) ^ (X * X) * (2 ^ X) ^ (3 * X))
        fun k hk => ?_).mono (by nlinarith [Nat.le_self_pow three_ne_zero X]) ?_
      · have hk' : k ≤ X := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans hd
        have c1 : aux_sym_4958 (p.coeff k) (X * X) ((2 ^ X) ^ (4 * X)) :=
          (aux_sym_2364 X _ (one_le_pow₀ aux_sym_3055) ha k).mono (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hd)) (by
            rw [pow_mul]
            exact (pow_le_pow_left₀ (by positivity) (by rw [pow_succ' _ 3]; gcongr) _).trans
              (pow_le_pow_right₀ (one_le_pow₀ aux_sym_3055) hd))
        refine ((c1.comp aux_sym_3055 aux_sym_10825).mul ((n1.pow k).mono (D' := X) (by omega) ?_)).mono (le_of_eq (by ring)) le_rfl
        rw [pow_mul]; exact pow_le_pow_right₀ (one_le_pow₀ aux_sym_3055) hk'
      · have : ((range (aux_sym_377 T a + 1)).card : ℝ) ≤ 2 ^ X := by
          rw [card_range]; exact_mod_cast (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
        rw [← pow_add, ← pow_add, ← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.mul_le_mul hX hX, Nat.mul_le_mul_left (X * X) hX]))
    (by
      rw [aux_sym_5830, funext G2, sum_congr rfl fun k _ => by rw [← co], ← nd, ← Polynomial.eval_eq_sum_range, aux_sym_838,
        Polynomial.eval_map_algebraMap, minpoly.aeval])
  rw [aux_sym_5830] at key
  obtain ⟨a', a1, a2, a3⟩ := (h0 _ L T aux_sym_5355.basis ℂ).2 φ (p.map (aux_sym_1037 T)) (N * aeval x l) (p1.map _)
    (fun k => co k ▸ aux_sym_8037 _ (aux_sym_1568 T) _) (by
      rw [nd, ← key]
      exact sum_congr rfl fun k _ => by rw [co, aux_sym_10227 φ (aux_sym_1568 T), funext hφ])
  rw [aux_sym_838, Polynomial.eval_map_algebraMap] at a2
  have : IsAlgClosure (AuxNs187 T) L := ⟨inferInstance, inferInstance⟩
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic a) a2
  have aux_sym_9551 : ∀ q : MvPolynomial (Fin m) ℤ, aeval (pt (g.toAlgHom.comp aux_sym_2706.val)) q = val φ (g (aeval ξ q)) := fun q => by
    rw [ga, aux_sym_10227 φ (aux_sym_6480 g)]; rfl
  refine aux_sym_2187 ⟨g.toAlgHom.comp aux_sym_2706.val, by rw [aux_sym_9551, hf, map_zero, aux_sym_290]⟩ (mem_univ _) ?_
  rw [aux_lem_6595 l1, one_mul, aux_sym_9551, sub_eq_zero]
  refine mul_left_cancel₀ aux_sym_10678 ?_
  rw [← a3, ← hg, h_step_39045, map_mul, map_natCast, aux_lem_585 φ (natCast_mem _ _) (by rw [ga]; exact aux_sym_8037 _ (aux_sym_6480 g) l)]
  simp

theorem aux_lem_13829 (sc : ringHomDef_13) (re : aux_sym_6091.auxDef_10561) (h0 : auxDef_6) (h3 : aux_sym_5587) : mvpolyComplexFinsetDef_13 := fun κ ι _ S j R hR hκ hi h => by
  classical
  let e := Fintype.equivFin κ
  obtain ⟨c, c1, c2⟩ := re _ R hR hκ
  obtain ⟨C', C1, aux_sym_2246⟩ := sc _ c (E 1 R) (hR.E 1) (aux_sym_8093 1 hκ) c1
  have aux_sym_7689 : 2 ≤ R := le_trans (by norm_num) hR
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, -, aux_sym_8729, aux_sym_5471, aux_sym_5355⟩ := aux_sym_2246 ℂ (S ∘ e.symm) R aux_sym_7689
  rw [aux_eq_lem_9873] at C1
  have hb : 9 * X ^ 3 ≤ E 5 R := aux_sym_302 hR (Le.mono (j := 5) (Le.mul Le.aux_sym_373 (Le.pow (Le.aux_sym_224 aux_sym_5471
    (Le.pow (Le.aux_decl_256 (aux_le_lem_6896 4 R)) (Le.aux_decl_256 C1))) Le.aux_sym_373)))
  have aux_sym_1009 : ∀ {σ τ : Type} (k : σ → τ) (p : MvPolynomial σ ℤ) D B, aux_sym_4958 p D B → aux_sym_4958 (rename k p) D B :=
    fun k p D B hp t ρ h1 h2 => by rw [aeval_rename]; exact hp _ ρ h1 fun i => h2 _
  have aux_sym_3759 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_5355.pos.ne'
  have aux_sym_6480 : ∀ i, ξ i ∈ aux_sym_4464 T := fun i => by
    have := mul_mem (aux_mem_lem_207 T (N : ℚ)⁻¹) (aux_sym_5355.hs i).aux_sym_6480
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ aux_sym_3759] at this
  have co : ∀ {σ : Type} (k : σ → Fin (Fintype.card κ)) (p : MvPolynomial σ ℤ),
      ((aeval (fun i => (⟨ξ (k i), aux_sym_6480 _⟩ : aux_sym_4464 T)) p : aux_sym_4464 T) : L) = aeval (ξ ∘ k) p := fun k p =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (aux_sym_4464 T).subtype.comp (aeval (fun i => (⟨ξ (k i), aux_sym_6480 _⟩ : aux_sym_4464 T)) : _ →ₐ[ℤ] aux_sym_4464 T).toRingHom)
      (g := (aeval (ξ ∘ k) : _ →ₐ[ℤ] L).toRingHom) (fun a => by simp) fun i => by simp) p
  have aux_sym_9054 : ∀ p : MvPolynomial (Fin (Fintype.card κ)) ℤ, val ev (aeval ξ p) = aeval (S ∘ e.symm) p := fun p => by
    rw [aux_sym_10227 ev aux_sym_6480, funext aux_sym_5355.aux_sym_4299]
  have up' : ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval ξ (rename e f) = 0 := fun f hf => by
    have := aeval_eq_zero_of_mvpoly_ring_hom_lem ev (fun i => (⟨ξ (e i), aux_sym_6480 _⟩ : aux_sym_4464 T)) j
      (by convert hi using 2 with i; rw [← aux_lem_9595 ev, aux_sym_5355.aux_sym_4299]; simp)
      (fun i => by
        obtain ⟨P, P0, aux_sym_918, aux_sym_3199⟩ := h i
        refine ⟨P, P0, Subtype.ext ((co (fun o : Option ι => e (o.elim i j)) P).trans ?_)⟩
        rw [← aeval_rename]
        refine c2 _ L _ X X _ T ξ ev N aux_sym_5355 (aux_sym_7689.trans aux_sym_8729) le_rfl le_rfl _
          ((aux_sym_1009 _ _ _ _ aux_sym_918).mono aux_sym_8729 (pow_le_pow_right₀ one_le_two aux_sym_8729)) ?_
        rw [aeval_rename, ← aux_sym_3199]
        exact congrArg (fun y => aeval y P) (funext fun o => by simp))
      f (by
        rw [← aux_sym_12 ev, co e, ← aeval_rename, aux_sym_9054, aeval_rename, ← hf]
        exact congrArg (fun y => aeval y f) (funext fun o => by simp))
    rw [aeval_rename, ← co e, this]; rfl
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {f : MvPolynomial κ ℤ | aux_sym_4958 f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0}).1
      (IsNoetherian.noetherian (R := MvPolynomial κ ℤ) _)
  refine ⟨𝓔, fun f hf => e1 hf, fun x hx f hf => ?_⟩
  have := aux_sym_23 h0 h3 aux_sym_5355 (aux_sym_7689.trans aux_sym_8729) (x ∘ e.symm) (fun p p1 p2 => by
    rw [← aeval_rename]
    refine (Ideal.span_le (I := RingHom.ker (aeval x : _ →ₐ[ℤ] ℂ).toRingHom)).2 hx
      (show rename e.symm p ∈ Submodule.span _ _ from e2 ▸ Submodule.subset_span ⟨?_, ?_⟩)
    · exact (aux_sym_1009 _ _ _ _ p1).mono hb (pow_le_pow_right₀ one_le_two hb)
    · rw [aeval_rename, ← aux_sym_9054, p2, aux_sym_290]) _ (up' f hf)
  rw [aeval_rename] at this
  exact Eq.trans (congrArg (fun y => aeval y f) (funext fun o => by simp)) this

end aux_sym_3620.Q
