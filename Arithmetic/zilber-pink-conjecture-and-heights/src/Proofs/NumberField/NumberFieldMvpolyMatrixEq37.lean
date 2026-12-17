import Proofs.NumberField.NumberFieldMvpolyMatrix120
import Proofs.NumberField.NumberFieldMvpolyMatrix121
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 Subring

theorem ring_hom_complex_eq_lem_2 (τ : aux_sym_4014 →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ c : aux_sym_4014, σ c = τ c :=
  (aux_sym_9078.F.aux_lem_3728 aux_sym_4014.toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)).1 τ
theorem aux_eq_lem_16149 {S R k : Type} [CommRing S] [CommRing R] [Field k] [IsAlgClosed k] {φ : S →+* R} (i : φ.IsIntegral)
    (j : Function.Injective φ) (ε : S →+* k) : ∃ ε' : R →+* k, ε'.comp φ = ε := by
  algebraize [φ]
  haveI := RingHom.ker_isPrime ε
  obtain ⟨q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := R) (RingHom.ker ε) ⊥
    ((RingHom.injective_iff_ker_eq_bot φ).1 j ▸ bot_le :)
  haveI : q.LiesOver (RingHom.ker ε) := ⟨e.symm⟩
  letI := ε.kerLift.toAlgebra
  haveI : FaithfulSMul (S ⧸ RingHom.ker ε) k := (faithfulSMul_iff_algebraMap_injective _ _).2 ε.kerLift_injective
  haveI : Module.IsTorsionFree (S ⧸ RingHom.ker ε) (R ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let ψ : (R ⧸ q) →ₐ[S ⧸ RingHom.ker ε] k := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩
section
variable {F : Type} [Field F] [CharZero F] {S : Subring F} {a : F}
def aux_sym_154 (S : Subring F) : Subring F where
  carrier := {a | ∃ n : ℕ, n ≠ 0 ∧ n * a ∈ S}
  mul_mem' := fun ⟨n, n0, u⟩ ⟨k, aux_sym_5270, w⟩ => ⟨n * k, mul_ne_zero n0 aux_sym_5270, by convert mul_mem u w using 1; push_cast; ring⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨n, n0, u⟩ ⟨k, aux_sym_5270, w⟩ => ⟨n * k, mul_ne_zero n0 aux_sym_5270, by
    convert add_mem (mul_mem (natCast_mem S k) u) (mul_mem (natCast_mem S n) w) using 1; push_cast; ring⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨n, n0, u⟩ => ⟨n, n0, by simpa using u⟩
theorem aux_le_lem_5954 : S ≤ aux_sym_154 S := fun a u => ⟨1, one_ne_zero, by simpa using u⟩
theorem aux_lem_32695 : letI := (inclusion (aux_le_lem_5954 (S := S))).toAlgebra; IsLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) (aux_sym_154 S) := by
  letI := (inclusion (aux_le_lem_5954 (S := S))).toAlgebra
  refine ⟨?_, fun ⟨a, n, n0, u⟩ => ⟨⟨⟨_, u⟩, _, n, mem_nonZeroDivisors_of_ne_zero n0, rfl⟩, Subtype.ext (mul_comm _ _)⟩,
    fun e => ⟨1, congrArg _ (inclusion_injective _ e)⟩⟩
  rintro ⟨_, n, m, rfl⟩
  have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (nonZeroDivisors.ne_zero m)
  exact .of_mul_eq_one ⟨(n : F)⁻¹, n, nonZeroDivisors.ne_zero m, by simp [this]⟩ (Subtype.ext (mul_inv_cancel₀ this))
theorem aux_ne_zero_lem_514 (i : IsIntegral (aux_sym_154 S) a) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral S (n * a) := by
  letI := (inclusion (aux_le_lem_5954 (S := S))).toAlgebra
  haveI := aux_lem_32695 (S := S)
  haveI : IsScalarTower S (aux_sym_154 S) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, n, m, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) a
  exact ⟨n, nonZeroDivisors.ne_zero m, u⟩
theorem ring_hom_eq_lem_77 {k : Type} [Field k] [CharZero k] (ε : S →+* k) : ∃ ε' : aux_sym_154 S →+* k, ε'.comp (inclusion aux_le_lem_5954) = ε := by
  letI := (inclusion (aux_le_lem_5954 (S := S))).toAlgebra
  haveI := aux_lem_32695 (S := S)
  exact ⟨_, IsLocalization.lift_comp (M := (nonZeroDivisors ℕ).map (Nat.castRingHom S)) (by
    rintro ⟨_, n, m, rfl⟩; simpa using nonZeroDivisors.ne_zero m)⟩
end
theorem aux_eq_lem_2629 {a : ℂ} (n : a ≠ 0) : (⊤ : ValuationSubring ℂ).valuation a = 1 :=
  ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨a, trivial⟩).1 (.of_mul_eq_one ⟨a⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ n)))
section
variable {D : AuxStruct54} {C : D.AuxNs171} {σ τ : ℂ ≃+* ℂ} {y y' y'' : aux_sym_3583 D.n ℝ} {u u' : ℕ → aux_sym_5046 D.n ℤ} {M : ℕ} {K : aux_sym_6424}
theorem aux_lem_4047 (h : C.AuxNs1714 σ y y' u) : ∃ w, C.AuxNs1714 σ.symm y' y w ∧ ∀ N, 0 < N → aux_sym_2711 N (w N * u N) 1 ∧ aux_sym_2711 N (u N * w N) 1 := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w', -, c⟩ := C.inv _ _ _ _ a
  refine ⟨w, a, fun N n => ⟨b N n, aux_lem_30736 (aux_lem_7282 (aux_lem_30736 (B := w' N * w N * u N) ?_ ?_) aux_sym_6933) (c N n)⟩⟩
  · simpa using aux_lem_7282 (aux_lem_4726 (c N n)) (aux_sym_6933 (A := u N))
  · simpa [mul_assoc] using aux_lem_7282 (aux_sym_6933 (A := w' N)) (b N n)
theorem aux_eq_lem_2786 (h : C.AuxNs1714 σ y y' u) (h' : C.AuxNs1714 σ y y'' u') (m : 0 < M) (e : aux_sym_2711 M (u M) (u' M)) : ∃ γ ∈ D.aux_sym_5807 M, y'' = aux_sym_47 γ y' := by
  obtain ⟨γ, k, a, b⟩ := aux_lt_lem_509 h h'
  obtain ⟨w, -, c⟩ := aux_lem_4047 h
  refine ⟨γ, aux_iff_lem_611.2 ⟨(aux_iff_lem_611.1 k).1, aux_lem_30736 ?_ (aux_lem_30736 (aux_lem_7282 (aux_lem_4726 (aux_lem_30736 e (b M m))) aux_sym_6933) (c M m).2)⟩, a⟩
  simpa [mul_assoc] using aux_lem_7282 (aux_sym_6933 (A := γ.1)) (aux_lem_4726 (c M m).2)
theorem aux_sym_7954.at (h : aux_sym_7954 C σ M) (l : AuxNs1460 M) (m : y ∈ D.X) : ∃ y' u, C.AuxNs1714 σ y y' u ∧ aux_sym_2711 M (u M) 1 :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨y', w, c, d⟩ := aux_exists_lem_121 a l.1 l.2 m; ⟨y', w, c, aux_lem_30736 d b⟩
theorem complex_lem_370 (m : y ∈ D.X) : C.AuxNs1714 (.refl ℂ) y y fun _ => 1 := by simpa [aux_sym_324] using complex_lem_128 (C := C) (one_mem _) m
theorem aux_sym_7954.aux_sym_169 : aux_sym_7954 C (.refl ℂ) M := ⟨_, _, _, complex_lem_370 (mem_connectedComponentIn D.mem), aux_sym_6933⟩
theorem aux_sym_7954.symm (h : aux_sym_7954 C σ M) (l : AuxNs1460 M) : aux_sym_7954 C σ.symm M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨w, c, d⟩ := aux_lem_4047 a
  ⟨_, _, w, c, aux_lem_30736 (by simpa using aux_lem_7282 (aux_sym_6933 (A := w M)) (aux_lem_4726 b)) (d M l.1).1⟩
theorem aux_sym_7954.trans (h : aux_sym_7954 C σ M) (h' : aux_sym_7954 C τ M) (l : AuxNs1460 M) : aux_sym_7954 C (σ.trans τ) M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨_, _, c, d⟩ := h'.at l (C.wf _ _ _ _ a).2.1
  ⟨_, _, _, C.mul _ _ _ _ _ _ _ a c, by simpa using aux_lem_7282 d b⟩
theorem aux_sym_7954.aux_sym_148 (h : aux_sym_7954 C σ M) (m : 0 < M) {M' : ℕ} (l : M' ∣ M) : aux_sym_7954 C σ M' :=
  let ⟨_, _, _, a, b⟩ := h; ⟨_, _, _, a, aux_lem_30736 (aux_lem_22748 a m l) (aux_sym_9260 l b)⟩
theorem aux_sym_34.symm (h : aux_sym_34 K σ) : aux_sym_34 K σ.symm := fun a m => σ.symm_apply_eq.2 (h a m).symm
theorem aux_sym_34.trans (h : aux_sym_34 K σ) (h' : aux_sym_34 K τ) : aux_sym_34 K (σ.trans τ) := fun a m => (congrArg τ (h a m)).trans (h' a m)
theorem aux_lem_11789 [FiniteDimensional ℚ K] (h : ∀ a : 𝓞 K, σ (a : K) = (a : K)) : aux_sym_34 K σ := fun a m => by
  haveI : NumberField K := ⟨⟩
  obtain ⟨b, c, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = (b : K) / (c : K) from (congrArg Subtype.val e).symm, map_div₀, h, h]
variable {V : ValuationSubring ℂ}
theorem AuxNs399.symm (h : AuxNs399 V σ) : AuxNs399 V σ.symm := fun x a => by
  simpa using (h _ (a.algHom σ.symm.toRingHom.toRatAlgHom)).symm
theorem AuxNs399.trans (h : AuxNs399 V σ) (h' : AuxNs399 V τ) : AuxNs399 V (σ.trans τ) := fun x a => (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
end

namespace aux_sym_1752
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y y' : aux_sym_3583 D.n ℝ} {a a' a'' : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' : ℕ} {i : Fin (C.r 3)} {j : Fin W.n} {σ τ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ} {u₀ : aux_sym_5046 D.n ℤ} {Ψ : W.F ≃+* W.F}
  {V : ValuationSubring ℂ}
theorem aux_le_lem_4089 : W.aux_sym_5530 (S ⊔ aux_sym_2745 W.F ⊤) ≤ aux_sym_154 (W.aux_sym_5530 S) := fun a h => by
  have : S ⊔ aux_sym_2745 W.F ⊤ ≤ W.aux_sym_5530 (aux_sym_154 S) := sup_le (aux_le_lem_5954.trans aux_le_lem_7668) (aux_le_lem_7038 fun c _ =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict (aux_sym_154 S) fun q =>
      ⟨q.den, q.den_ne_zero, (congrArg (· ∈ S) (by rw [← map_natCast (Rat.castHom W.F), ← map_mul, q.den_mul_eq_num, map_intCast])).mpr
        (intCast_mem S q.num)⟩) _ (Subsingleton.elim _ _))
  exact aux_ne_zero_lem_514 (aux_le_lem_3048 this h)
theorem ring_hom_complex_eq_lem_33 (ε : S →+* ℂ) : ∃ ε' : W.aux_sym_5530 (S ⊔ aux_sym_2745 W.F ⊤) →+* ℂ, ε'.comp (inclusion (le_sup_left.trans aux_le_lem_7668)) = ε := by
  obtain ⟨ε₁, rfl⟩ := aux_eq_lem_16149 (φ := inclusion (aux_le_lem_7668 (S := S))) (fun a => integralClosure.isIntegral a) (inclusion_injective _) ε
  obtain ⟨ε₂, rfl⟩ := ring_hom_eq_lem_77 ε₁
  exact ⟨ε₂.comp (inclusion aux_le_lem_4089), rfl⟩
theorem aux_le_lem_8818 : W.B ⊤ M i ≤ aux_sym_154 (W.B O M i) := fun _ h =>
  let ⟨n, a, b⟩ := aux_le_lem_4089 (S := W.Z O i) (aux_le_lem_8333 (aux_sym_3820 le_sup_right fun l => le_sup_left (a := W.Z O i) (aux_mem_lem_1974 l)) h.2)
  ⟨n, a, mul_mem (natCast_mem _ n) h.1, b⟩
theorem aux_le_lem_10340 (l : S ≤ S' ⊔ aux_sym_2745 W.F O) : aux_sym_154 S ≤ S' ⊔ aux_sym_2745 W.F ⊤ := fun a ⟨n, n0, h⟩ => by
  simpa [n0] using mul_mem (le_sup_right (a := S') (aux_sym_3826 (O := ⊤) (c := (n : aux_sym_4014)⁻¹) trivial)) (sup_le_sup_left (aux_le_lem_7153 le_top) _ (l h))
theorem AuxStruct247.c (h : W.AuxStruct247 σ u Ψ) (c : aux_sym_4014) : Ψ (algebraMap _ _ c) = algebraMap _ _ (aux_sym_273 σ c) := h.cs c _ rfl
theorem AuxStruct247.c' (h : W.AuxStruct247 σ u Ψ) (c : aux_sym_4014) : Ψ.symm (algebraMap _ _ c) = algebraMap _ _ (aux_sym_273 σ.symm c) :=
  Ψ.symm_apply_eq.2 (h.cs _ c (σ.apply_symm_apply _).symm).symm
theorem AuxStruct247.aux_sym_5530 (h : W.AuxStruct247 σ u Ψ) (d : AuxNs399 V σ) : Ψ a ∈ W.aux_sym_5530 (W.Z V.toSubring i) ↔ a ∈ W.aux_sym_5530 (W.Z V.toSubring i) := by
  have k : ∀ (σ : ℂ ≃+* ℂ) (Ψ : W.F ≃+* W.F), AuxNs399 V σ → (∀ c, Ψ (algebraMap _ _ c) = algebraMap _ _ (aux_sym_273 σ c)) →
      (∀ l, Ψ (W.f i l) = W.f i l) → ∀ a ∈ W.aux_sym_5530 (W.Z V.toSubring i), Ψ a ∈ W.aux_sym_5530 (W.Z V.toSubring i) := fun σ Ψ d c f a =>
    mem_of_ring_hom_lem_18 Ψ.toRingHom fun s m => aux_le_lem_7668 (aux_sym_3820 (S := (W.Z V.toSubring i).comap Ψ.toRingHom) (aux_le_lem_7038 fun x u =>
      (congrArg (· ∈ W.Z V.toSubring i) (c x)).mpr (le_sup_left (a := aux_sym_2745 _ _) (aux_sym_3826 ((d _ (mem_algebraicClosure_iff.1 x.2)).2 u))))
      (fun l => (congrArg (· ∈ W.Z V.toSubring i) (f l)).mpr (aux_mem_lem_1974 l)) m)
  exact ⟨fun m => Ψ.symm_apply_apply a ▸ k _ _ d.symm h.c' (fun l => Ψ.symm_apply_eq.2 (h.fx i l).symm) _ m, k _ _ d h.c (h.fx i) a⟩
theorem AuxStruct247.B (h : W.AuxStruct247 σ u Ψ) (d : AuxNs399 V σ) (l : AuxNs1460 M) : Ψ a ∈ W.B V.toSubring M i ↔ a ∈ W.B V.toSubring M i :=
  and_congr (h.lv M l a).1 (h.aux_sym_5530 d)
theorem aux_sym_8668.aux_decl_314 {u₁ : aux_sym_5046 D.n ℤ} (h : W.aux_sym_8668 σ M u₀ a a') (e : aux_sym_2711 M u₁ u₀) : W.aux_sym_8668 σ M u₁ a a' := fun y y' w z m c => h y y' w z m (aux_lem_30736 c e)
theorem aux_sym_8668.aux_sym_148 (h : W.aux_sym_8668 σ M u₀ a a') (m : 0 < M') (l : M ∣ M') : W.aux_sym_8668 σ M' u₀ a a' := fun y y' w z k c =>
  h y y' w z k (aux_lem_30736 (aux_lem_22748 k m l) (aux_sym_9260 l c))
theorem AuxNs635.aux_sym_35 {N p : ℕ} {v : aux_sym_360 p} (P : W.AuxNs635 N v) [FiniteDimensional ℚ K] (d : AuxNs399 v.V σ) : aux_sym_34 K σ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ v.V → ∃ w : v.V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a m u => ⟨⟨_, sub_mem ((d a ((Algebra.IsAlgebraic.isAlgebraic (⟨a, m⟩ : K)).algHom K.val)).2 u) u⟩, by simp⟩
    | succ n ih =>
      intro a m u
      obtain ⟨z, e⟩ := P.pr.2.2.2 a m u
      refine (ih _ (div_mem (sub_mem m (intCast_mem K z)) (natCast_mem K p)) e).imp fun w hw => ?_
      rw [pow_succ', mul_assoc, ← hw, map_div₀, map_sub, map_intCast, map_natCast]; field_simp; ring
  have e : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m u => by
    obtain ⟨w, hw⟩ := k 0 a m u
    have := P.pr.2.2.1.toIsHausdorff.haus w fun n => by
      obtain ⟨x, hx⟩ := k n a m u
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨x, Subtype.ext (by simpa using hw.symm.trans hx)⟩
    simpa [this, sub_eq_zero] using hw
  exact fun a m => (v.V.mem_or_inv_mem a).elim (e a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (e _ (inv_mem m) u))
theorem AuxNs635.aux_sym_344 {N p : ℕ} {v : aux_sym_360 p} (P : W.AuxNs635 N v) : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := ((P.pr.1.coprime_iff_not_dvd.2 fun d => P.pr.2.1 (d.mul_left 3)).cast : IsCoprime (p : v.V) N)
  refine (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u => ?_))
  exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right u))

variable {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (A : W.AuxNs5052 H N)
include A
namespace AuxNs5052
theorem aux_sym_764 (h : W.AuxStruct247 σ u Ψ) (k : aux_sym_34 K σ) (m : a ∈ W.S j) : Ψ a = a := by
  have c : ∀ b, Ψ (W.κ b) = W.κ b := fun b => let ⟨c, e, _, w⟩ := A.aux_sym_10288 b; w ▸ h.cs c c (e ▸ k _ (b : K).2).symm
  refine (A.aux_sym_9409 (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨c, h.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ ?_)⟩ m
  exact aux_lem_80 (S := Ψ.toRingHom.eqLocus (.id _)) c (h.fx _) _
theorem aux_lem_19665 (k : aux_sym_34 K σ) : aux_sym_7954 C σ 3 :=
  ⟨_, (C.ex 3 σ three_pos dvd_rfl (k _ A.fin.2.1)).1 _ (mem_connectedComponentIn D.mem)⟩
theorem aux_lem_23649 (l : W.S j ≤ S) (h : W.auxDef_241 S σ) : aux_sym_34 K σ :=
  haveI := A.fin.1; aux_lem_11789 fun a => let ⟨c, e, _, w⟩ := A.aux_sym_10288 a; e ▸ h c (w ▸ l (A.aux_mem_lem_64 a))
theorem alg_hom_lem_137 (c : aux_sym_4014) : W.aux_sym_8668 σ M u₀ (algebraMap _ _ c) (algebraMap _ _ (aux_sym_273 σ c)) := fun _ _ _ _ m _ e =>
  (A.aux_lem_23390 e.1 c).aux_lem_361 e ▸ A.aux_lem_23390 (C.wf _ _ _ _ m).2.1 _
theorem aux_lem_8405 (l : 0 < M) (m : a' ∈ W.AuxNs34 M)
    (h : ∀ y z, W.aux_sym_9184 y a z → ∃ y' u, C.AuxNs1714 σ y y' u ∧ aux_sym_2711 M (u M) u₀ ∧ W.aux_sym_9184 y' a' (σ z)) : W.aux_sym_8668 σ M u₀ a a' := fun y _ _ z k c e => by
  obtain ⟨_, _, k', c', e'⟩ := h y z e
  obtain ⟨γ, g, rfl⟩ := aux_eq_lem_2786 k' k l (aux_lem_30736 c' (aux_lem_4726 c))
  exact A.aux_lem_15300 g m e'
theorem complex_lem_33 (l : 0 < M) (m : a ∈ W.AuxNs34 M) : W.aux_sym_8668 (.refl ℂ) M 1 a a := A.aux_lem_8405 l m fun _ _ e => ⟨_, _, complex_lem_370 e.1, aux_sym_6933, e⟩
theorem aux_lem_21718 (k : aux_sym_34 K σ) (m : C.AuxNs1714 σ y y' u) (l : 0 < M) (h : W.aux_sym_8668 σ M (u M) a a') (h' : W.aux_sym_8668 σ M (u M) a a'') : a' = a'' := by
  classical
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  obtain ⟨L, q, e⟩ := A.aux_sym_5190 (Ψ.symm (a' - a''))
  obtain ⟨x, r, t⟩ := A.den {a, Ψ.symm (a' - a'')}
  obtain ⟨z, e1, -⟩ := t a (by simp)
  obtain ⟨z', e2, aux_sym_7858⟩ := t (Ψ.symm (a' - a'')) (by simp)
  obtain ⟨x', w, n, g⟩ := aux_exists_lem_121 m (mul_pos l q.1) (q.2.mul_left M) r
  have cg : ∀ Q, Q ∣ M * L → aux_sym_2711 Q (w Q) (u Q) := fun Q d =>
    aux_lem_30736 (aux_lem_22748 n (mul_pos l q.1) d) (aux_lem_30736 (aux_sym_9260 d g) (aux_lem_4726 (aux_lem_22748 m (mul_pos l q.1) d)))
  have := (c.lv L q _).2 e x x' w z' n (cg _ (dvd_mul_left _ _)) e2
  rw [Ψ.apply_symm_apply] at this
  have := this.aux_lem_361 ((h x x' w z n (cg _ (dvd_mul_right _ _)) e1).aux_sym_60 (h' x x' w z n (cg _ (dvd_mul_right _ _)) e1))
  exact sub_eq_zero.1 ((map_eq_zero Ψ.symm).1 (aux_sym_7858 (by simpa using this)))
theorem aux_iff_lem_334 (k : aux_sym_34 K σ) (l : AuxNs1460 M) (m : aux_sym_7954 C σ M) : ∃ u Ψ, W.AuxStruct247 σ u Ψ ∧ ∀ a ∈ W.AuxNs34 M, ∀ a', W.aux_sym_8668 σ M 1 a a' ↔ Ψ a = a' := by
  obtain ⟨_, _, u, m, g⟩ := m
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  exact ⟨u, Ψ, c, fun a e a' => ⟨fun h => A.aux_lem_21718 k m l.1 ((c.lv M l a).2 e) (h.aux_decl_314 g), fun h => h ▸ ((c.lv M l a).2 e).aux_decl_314 (aux_lem_4726 g)⟩⟩
theorem subring_iff_lem_4 (k : aux_sym_34 K σ) (l : AuxNs1460 M) : ∃ T : Subring W.F, ∀ a ∈ W.AuxNs34 M, a ∈ T ↔ W.aux_sym_8668 σ M 1 a a := by
  by_cases m : aux_sym_7954 C σ M
  · obtain ⟨_, Ψ, -, h⟩ := A.aux_iff_lem_334 k l m
    exact ⟨Ψ.toRingHom.eqLocus (.id _), fun a e => (h a e a).symm⟩
  · exact ⟨⊤, fun a _ => ⟨fun _ y y' u _ q c => (m ⟨y, y', u, q, c⟩).elim, fun _ => trivial⟩⟩
theorem aux_lem_25545 (k : aux_sym_34 K σ) (l : AuxNs1460 M) (m : a ∈ W.S j) : W.aux_sym_8668 σ M u₀ a a := fun y y' u z q _ e => by
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k q
  exact A.aux_sym_764 c k m ▸ (c.lv M l a).2 (A.aux_le_lem_10060 l.2 m) y y' u z q aux_sym_6933 e
theorem aux_lem_3477 (l : AuxNs1460 M) (m : aux_sym_7954 C σ M) (m' : aux_sym_7954 C τ M) (e : a'' ∈ W.AuxNs34 M) (h : W.aux_sym_8668 σ M 1 a a') (h' : W.aux_sym_8668 τ M 1 a' a'') :
    W.aux_sym_8668 (σ.trans τ) M 1 a a'' := A.aux_lem_8405 l.1 e fun y z q =>
  let ⟨_, _, b, c⟩ := m.at l q.1; let ⟨_, _, b', c'⟩ := m'.at l (C.wf _ _ _ _ b).2.1
  ⟨_, _, C.mul _ _ _ _ _ _ _ b b', by simpa using aux_lem_7282 c' c, h' _ _ _ _ b' c' (h _ _ _ _ b c q)⟩
theorem aux_lem_2776 (k : aux_sym_34 K σ) (l : AuxNs1460 M) (m : aux_sym_7954 C σ M) (e : a' ∈ W.AuxNs34 M) (h : W.aux_sym_8668 σ M 1 a a') : W.aux_sym_8668 σ.symm M 1 a' a := by
  obtain ⟨_, Ψ, c, w⟩ := A.aux_iff_lem_334 k.symm l (m.symm l)
  have := A.aux_lem_3477 l m (m.symm l) ((c.lv M l _).1.2 e) h ((w _ e _).2 rfl)
  rw [RingEquiv.self_trans_symm] at this
  exact (w _ e _).2 (A.ext fun y z q => this _ _ _ _ (complex_lem_370 q.1) aux_sym_6933 q).symm
theorem aux_lem_2761 (n : V.valuation N = 1) (l : AuxNs1460 M) (h : W.S j ≤ S) (h' : S ≤ W.S j ⊔ W.B V.toSubring M (W.i j)) :
    W.AuxNs231 V.toSubring M (W.i j) S := by
  refine ⟨l, h'.trans (sup_le (A.aux_le_lem_10060 l.2) inf_le_left), _, A.aux_le_lem_10060 l.2 (A.aux_mem_lem_1720 j), (A.gen j).2.1,
    aux_le_lem_7668 (le_sup_left (a := S) (h (A.aux_sym_9409.1 le_rfl).2.2)), fun a m => ?_⟩
  obtain ⟨n, u⟩ := (sup_le ((le_sup_left.trans (A.eq_of_complex_lem_124 V n).le).trans fun _ ⟨n, u⟩ => ⟨n, aux_le_lem_7668 u⟩) (inf_le_right.trans (aux_le_lem_1737 _)) :
    W.S j ⊔ W.B V.toSubring M (W.i j) ≤ aux_sym_7481 _ _ (aux_le_lem_7668 (A.mem_of_complex_lem_158 V))) (h' m)
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem (aux_le_lem_7668 (A.mem_of_complex_lem_158 V)) u⟩
theorem aux_lem_22668 (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, IsUnit (⟨_, A.aux_mem_lem_1739 l⟩ : W.S j) := by
  obtain ⟨T, m, q⟩ := A.aux_eq_lem_16425 j
  refine ⟨T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  refine .of_mul_eq_one (⟨_, aux_lem_80 A.aux_mem_lem_64 A.aux_mem_lem_1739 P⟩ * ⟨_, (A.aux_sym_9409.1 le_rfl).2.2⟩) (Subtype.ext ?_)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [aux_sym_1752.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
theorem aux_sym_653 (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.AuxNs231 O M (W.i j) S) : ∃ (σ : ℂ ≃+* ℂ) (y : _), W.aux_sym_3628 y (σ.symm.toRingHom.comp ε) := by
  obtain ⟨lv, sl, h, hl, h0, hi, k⟩ := o
  obtain ⟨ε, rfl⟩ := ring_hom_complex_eq_lem_33 ε
  have b : W.B ⊤ M (W.i j) ≤ W.aux_sym_5530 (S ⊔ aux_sym_2745 W.F ⊤) := inf_le_right.trans (aux_le_lem_8333 (A.aux_le_lem_1309.trans (sup_le_sup_right l _)))
  obtain ⟨σ, e⟩ := ring_hom_complex_eq_lem_2 (ε.comp ((algebraMap aux_sym_4014 W.F).codRestrict _ fun c => aux_le_lem_7668 (le_sup_right (a := S) (aux_sym_3826 trivial))))
  obtain ⟨T, m, q⟩ := A.aux_lem_22668 j
  obtain ⟨y, u⟩ := A.aux_sym_8060 M _ (σ.symm.toRingHom.comp (ε.comp (inclusion b))) lv (fun a c w => σ.symm_apply_eq.2
    ((congrArg ε (Subtype.ext w)).trans (e c).symm)) (A.aux_sym_1398 j) ⟨T, m, fun r t a w => (congrArg (fun x => σ.symm (ε x)) (Subtype.ext w)).trans_ne
      ((q r t).map (σ.symm.toRingHom.comp (ε.comp (inclusion (l.trans (le_sup_left.trans aux_le_lem_7668)))))).ne_zero⟩
  have hb : h ∈ W.B ⊤ M (W.i j) := let ⟨n, w⟩ := k 1 (one_mem _)
    ⟨hl, aux_le_lem_8333 (le_of_subring_complex_lem_2 le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w))⟩
  have n : σ.symm (ε ⟨h, b hb⟩) ≠ 0 := ((IsUnit.of_mul_eq_one ⟨h⁻¹, aux_le_lem_8333 (sup_le_sup_left (aux_le_lem_7153 le_top) _) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map (σ.symm.toRingHom.comp ε)).ne_zero
  refine ⟨σ, y, fun a => ?_⟩
  obtain ⟨r, w⟩ := k a a.2
  convert A.aux_decl_448 (u ⟨_, mul_mem (pow_mem hl _) (sl a.2), aux_le_lem_8333 (le_of_subring_complex_lem_2 le_top) w⟩) ((u ⟨h, hb⟩).pow (r + 1)) (pow_ne_zero _ n) using 1
  · simp [h0]
  · refine eq_div_of_mul_eq (pow_ne_zero _ n) ?_
    rw [mul_comm, ← map_pow]
    exact (map_mul (σ.symm.toRingHom.comp ε) _ _).symm
theorem aux_sym_8597 (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.AuxNs231 O M (W.i j) S) (h : ∀ (σ : ℂ ≃+* ℂ) y, W.aux_sym_3628 y (σ.symm.toRingHom.comp ε) →
    aux_sym_7954 C σ M ∧ ∀ a ∈ S, W.aux_sym_8668 σ M 1 a a) : ∃ y, W.aux_sym_3628 y ε := by
  obtain ⟨σ, y, u⟩ := A.aux_sym_653 ε l o
  obtain ⟨y', w, m, c⟩ := (h σ y u).1.at o.1 u.aux_sym_208
  exact ⟨y', fun a => σ.apply_symm_apply (ε a) ▸ (h σ y u).2 a a.2 y y' w _ m c (u a)⟩
theorem ring_hom_complex_exists_lem_3 {ε : S →+* ℂ} (h : W.aux_sym_3628 y ε) : ∃ ε' : ↥(S ⊔ aux_sym_2745 W.F O) →+* ℂ, ∀ y', W.aux_sym_3628 y' ε → W.aux_sym_3628 y' ε' := by
  have k := aux_sym_9066 h.aux_sym_208 (sup_le h.le (aux_le_lem_7038 (O := O) fun c _ => (A.aux_lem_23390 h.aux_sym_208 c).aux_sym_208))
  refine ⟨_, fun y' h' => .aux_decl_213 (((k.aux_sym_81 _).aux_lem_361 h).symm ▸ h') fun ⟨_, c, m, rfl⟩ => ?_⟩
  exact (A.aux_lem_23390 h.aux_sym_208 c).aux_lem_361 (k.aux_sym_81 le_sup_right ⟨_, c, m, rfl⟩) ▸ A.aux_lem_23390 h'.aux_sym_208 c
theorem iff_of_ring_hom_complex_lem_8 {ε : S →+* ℂ} (lv : AuxNs1460 M) (l : S ≤ W.AuxNs34 M) (f : W.B O M (W.i j) ≤ S ⊔ aux_sym_2745 W.F O) (h : W.aux_sym_3628 y ε) :
    W.aux_sym_3628 y' ε ↔ ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_6671.aux_sym_47 γ y := by
  obtain ⟨ε', k⟩ := A.ring_hom_complex_exists_lem_3 (O := ⊤) h
  exact ⟨fun h' => A.sep M _ _ y y' lv (A.aux_sym_1398 j) ((k y h).aux_sym_81 (aux_le_lem_8818.trans (aux_le_lem_10340 f))) ((k y' h').aux_sym_81 _),
    fun ⟨γ, m, e⟩ a => e ▸ A.aux_lem_15300 m (l a.2) (h a)⟩
end AuxNs5052
end aux_sym_1752

theorem aux_sym_283 : AuxNs189 := fun D C s K W l H N A j => by
  haveI := A.fin.1
  refine ⟨fun O M S ε => A.aux_sym_653 ε, fun ε => ⟨⟨fun ⟨y, h⟩ b a e => (h b).aux_lem_361 (e ▸ A.aux_lem_10138 h.aux_sym_208 a), fun h => A.aux_sym_8597 ε le_rfl
    (A.aux_lem_2761 (aux_eq_lem_2629 (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) aux_lem_7786 le_rfl le_sup_left) fun σ y u => ?_⟩, fun y y' =>
      A.iff_of_ring_hom_complex_lem_8 aux_lem_7786 (A.aux_le_lem_10060 dvd_rfl) ((A.aux_sym_2804 _).trans A.aux_le_lem_1309)⟩, fun V M S ε r => ⟨fun h => A.aux_sym_8597 ε r.le r.aux_sym_10587 fun σ y u => ?_,
    fun y y' => A.iff_of_ring_hom_complex_lem_8 r.aux_sym_10587.1 r.aux_sym_10587.2.1 r.full⟩⟩
  · have k : aux_sym_34 K σ := aux_lem_11789 fun a => (σ.symm_apply_eq.1 ((u ⟨_, A.aux_mem_lem_64 a⟩).aux_lem_361 (A.aux_lem_10138 u.aux_sym_208 a))).symm.trans (h _ a rfl)
    exact ⟨A.aux_lem_19665 k, fun a => A.aux_lem_25545 k aux_lem_7786⟩
  · have k : W.auxDef_241 S σ := fun c m => (σ.symm_apply_eq.1 ((u ⟨_, m⟩).aux_lem_361 (A.aux_lem_23390 u.aux_sym_208 c))).symm.trans (h _ c rfl)
    exact ⟨(r.aux_sym_6944 σ).1 k, (r.aux_sym_6944 σ).2 (.inl k)⟩

end aux_sym_6671.aux_sym_2206
