import Proofs.NumberField.NumberFieldMvpolyMatrix120
import Proofs.NumberField.NumberFieldMvpolyMatrix121
import Proofs.Derivation.DerivationMatrixDetEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9640
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752
open Subring (inclusion closure)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y y' : aux_sym_3583 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : aux_sym_5046 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : aux_sym_360 p} {H : aux_sym_7836.AuxNs4060 s.N l}
section
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
theorem of_ring_hom_lem_235 {f : R →+* R'} {g : R' →+* R''} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition f g a b
theorem aux_lem_465 (h : IsHausdorff (Ideal.span {(p : R)}) R) {a : R} (f : ∀ k, (p : R) ^ k ∣ a) : a = 0 := h.haus a fun k => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact f k
theorem aux_lem_110 {n : ℕ} {P : aux_sym_7961.aux_sym_6279 R s.N n} {𝒬} {φ : R →+* R'} {g} (h : aux_sym_7961.AuxNs199 P 𝒬 φ g) (η : R' →+* R'') :
    aux_sym_7961.AuxNs199 P 𝒬 (η.comp φ) (g.map η) := by
  refine ⟨⟨h.1.1.map η.mapMatrix, fun x => (aux_sym_7961.P.eq_of_matrix_ring_hom_lem_18 (c' := fun i => (s.L.c i).map Int.cast) h.1.2.1 η x).trans ?_, ?_⟩, fun Q m => ?_⟩
  · congr 1; ext; simp [aux_sym_7961.aux_decl_296, ad, Matrix.sum_apply]
  · have := congrArg (·.map η) h.1.2.2
    simp only [Matrix.map_mul, aux_sym_7961.P.eq_of_ring_hom_lem_248, aux_sym_7961.aux_sym_6279.ad, aux_sym_7961.P.eq_of_ring_hom_lem_58] at this
    exact this
  · rw [← MvPolynomial.map_map, ← h.2 Q m, aux_sym_7961.aux_sym_6682, aux_sym_7961.aux_sym_6682, eval₂_comp_left]
    congr 1
    · exact Subsingleton.elim _ _
    · funext i; simp [mulVec, dotProduct]
theorem aux_eq_lem_9693 {n : ℕ} {P : aux_sym_7961.aux_sym_6279 R N n} (ok : P.AuxNs149) (u : IsUnit (2 : R)) : ∃ r : Matrix (Fin N) (Fin n) R, P.l * r = 1 := by
  have hh : aux_sym_7961.aux_decl_296 P.c P.h *ᵥ P.h = 0 := funext fun k => u.mul_right_eq_zero.1 (by
    have e : (aux_sym_7961.aux_decl_296 P.c P.h *ᵥ P.h) k = ∑ j, ∑ i, P.h i * P.c i k j * P.h j := by
      simp [aux_sym_7961.aux_decl_296, mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [two_mul, e]
    nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring)
  have aux_sym_2211 : P.l *ᵥ P.h = 0 := by rw [← neg_eq_zero, ← neg_mulVec, ← ok.aux_sym_8744.2, ← mulVec_mulVec, hh, mulVec_zero]
  refine ⟨of fun a i => P.d i (P.h a) - (P.Γ i *ᵥ P.h) a, Matrix.ext fun b i => ?_⟩
  have k : (P.d i ∘ P.l b + P.l b ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.aux_sym_1211 i b
  have e := congrArg (P.d i) (congrFun aux_sym_2211 b)
  rw [add_dotProduct, ← dotProduct_mulVec] at k
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Pi.zero_apply, map_zero,
    Function.comp_apply, mul_comm (P.h _) (P.d i _)] at e k
  simp only [Matrix.mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, mulVec, dotProduct, one_apply, eq_comm (a := b)]
  split_ifs at k ⊢ <;> linear_combination e - k
end
def aux_sym (S : Subring W.F) (f : W.F →+* W.F) : S ≃+* S.map f := S.equivMapOfInjective f f.injective
theorem eq_of_ring_hom_lem_357 {f : W.F →+* W.F} (a : S.map f) : f ((aux_sym S f).symm a) = a := congrArg Subtype.val ((aux_sym S f).apply_symm_apply a)
theorem of_ring_hom_lem_145 {f : W.F →+* W.F} {φ : S →+* T} (h : ∀ a, (φ a).1 = f a) (e : S.map f ≤ T) (t : φ.Etale) : (inclusion e).Etale := by
  rw [show inclusion e = φ.comp (aux_sym S f).symm.toRingHom from RingHom.ext fun a => Subtype.ext ((h _).trans (eq_of_ring_hom_lem_357 a)).symm]
  exact of_ring_hom_lem_235 (.of_bijective (aux_sym S f).symm.bijective) t

theorem aux_lem_4929 {n : ℕ} {a b c : aux_sym_5046 n ℤ} (h : aux_sym_2711 M (a * b) 1) (h' : aux_sym_2711 M (b * c) 1) : aux_sym_2711 M a c := by
  have := aux_lem_30736 (aux_lem_4726 (aux_lem_7282 (aux_sym_6933 (A := a)) h')) (mul_assoc a b c ▸ aux_lem_7282 h (aux_sym_6933 (A := c)))
  rwa [mul_one, one_mul] at this
theorem aux_lem_4047 (h : C.AuxNs1714 σ y y' u) (m : 0 < M) : ∃ u', C.AuxNs1714 σ.symm y' y u' ∧ aux_sym_2711 M (u' M * u M) 1 ∧ aux_sym_2711 M (u M * u' M) 1 := by
  obtain ⟨u', a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w, -, c⟩ := C.inv _ _ _ _ a
  exact ⟨u', a, b M m, aux_lem_30736 (aux_lem_7282 (aux_lem_4726 (aux_lem_4929 (c M m) (b M m))) aux_sym_6933) (c M m)⟩
theorem aux_lem_7212 (aux_sym_8472 : auxDef_5913) (k : aux_sym_10430 D D d α) (h : C.AuxNs1714 σ y y' u) (e : M' * d ^ 2 ∣ M) (L : AuxNs1460 M') (m : 0 < M) (c : aux_sym_2711 M (u M) 1) :
    ∃ u', C.AuxNs1714 σ (aux_sym_79 α y) (aux_sym_79 α y') u' ∧ aux_sym_5838 u u' α α ∧ aux_sym_2711 M' (u' M') 1 := by
  obtain ⟨B, hB⟩ := (aux_iff_lem_2089.1 k).2.2.2.2.1
  have := aux_lem_7282 (aux_sym_6933 (A := B)) (aux_lem_4726 (aux_lem_30736 (aux_lem_22748 h m e) (aux_sym_9260 e c)))
  exact (aux_sym_8472 D C σ d α y y' u k h).2.2 α B B 1 M' k hB hB L aux_sym_6933 (by rwa [one_mul, ← mul_one B, mul_assoc, one_mul])
theorem aux_lem_19041 (c : aux_sym_4014) : IsAlgebraic ℚ c.1 := mem_algebraicClosure_iff.1 c.2
theorem aux_lem_8485 (h : AuxNs399 V σ) : AuxNs399 V σ.symm := fun x a => by
  rw [← h (σ.symm x) (a.algHom σ.symm.toRingHom.toRatAlgHom), σ.apply_symm_apply]
theorem aux_lem_4443 {τ} (h : AuxNs399 V σ) (h' : AuxNs399 V τ) : AuxNs399 V (σ.trans τ) := fun x a =>
  (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
variable (W σ M) in
def aux_sym_7723 : Subring W.F := ⨅ (Ψ : W.F ≃+* W.F) (_ : ∃ y y' u, C.AuxNs1714 σ y y' u ∧ aux_sym_2711 M (u M) 1 ∧ W.AuxStruct247 σ u Ψ), Ψ.toRingHom.eqLocus (.id _)
theorem aux_iff_lem_1878 : a ∈ aux_sym_7723 W M σ ↔ ∀ Ψ y y' u, C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) 1 → W.AuxStruct247 σ u Ψ → Ψ a = a := by
  simp only [aux_sym_7723, Subring.mem_iInf, forall_exists_index, and_imp]; rfl
theorem aux_mem_lem_541 (h : a ∈ aux_sym_7723 W M σ) : a⁻¹ ∈ aux_sym_7723 W M σ := aux_iff_lem_1878.2 fun Ψ y y' u b c e => by rw [map_inv₀, aux_iff_lem_1878.1 h Ψ y y' u b c e]
theorem approx (P : W.AuxNs635 N v) (k : ℕ) : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ^ k ∈ v.V := by
  induction k with
  | zero => exact fun a _ h => ⟨0, by simpa using h⟩
  | succ k ih =>
    intro a m h
    obtain ⟨z, e⟩ := P.pr.2.2.2 a m h
    obtain ⟨w, e⟩ := ih _ (div_mem (sub_mem m (intCast_mem _ z)) (natCast_mem _ p)) e
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
    exact ⟨z + p * w, by convert e using 1; push_cast; field_simp; ring⟩
theorem aux_lem_3903 (o : W.AuxNs231 O M i S) (ST : S ≤ T) (aux_sym_2321 : T ≤ W.AuxNs34 M) (aux_sym_8722 : b ∈ W.AuxNs34 M) (aux_sym_6713 : b ≠ 0) (h_step_857 : b ∈ W.aux_sym_5530 (S ⊔ aux_sym_2745 W.F O))
    (gi : b⁻¹ ∈ W.aux_sym_5530 (T ⊔ aux_sym_2745 W.F O)) (hT : ∀ U, W.aux_sym_5530 (S ⊔ aux_sym_2745 W.F O) ≤ U → b⁻¹ ∈ U → T ≤ U) : W.AuxNs231 O M i T := by
  obtain ⟨L, -, h, hL, h0, hi, hn⟩ := o
  have hI : h ∈ W.aux_sym_5530 (W.Z O i) := let ⟨n, e⟩ := hn 1 (one_mem _); aux_iff_lem_2097.2 (.of_pow n.succ_pos (aux_iff_lem_2097.1 (mul_one (h ^ _) ▸ e)))
  have aux_sym_1247 := aux_le_lem_1582 hI (sup_le (fun a m => let ⟨n, e⟩ := hn a m; ⟨n + 1, e⟩) ((le_sup_left.trans aux_le_lem_7668).trans (aux_le_lem_1737 hI)))
  obtain ⟨m, hm⟩ := aux_sym_1247 h_step_857
  have h1 := mul_mem hI hm
  have hi' := aux_le_lem_8333 (sup_le_sup_right ST _) hi
  refine ⟨L, aux_sym_2321, _, mul_mem hL (mul_mem (pow_mem hL m) aux_sym_8722), mul_ne_zero h0 (mul_ne_zero (pow_ne_zero _ h0) aux_sym_6713), by
    rw [mul_inv, mul_inv, ← inv_pow]; exact mul_mem hi' (mul_mem (pow_mem hi' m) gi), fun a t => ?_⟩
  obtain ⟨n, e⟩ := hT (aux_sym_7481 _ _ h1) (aux_sym_1247.trans (aux_le_lem_1628 hI h0 (aux_le_lem_1737 h1) ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ h0]⟩))
    ⟨1, by rw [pow_one, ← mul_assoc, mul_inv_cancel_right₀ aux_sym_6713]; exact mul_mem hI (pow_mem hI m)⟩ t
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem h1 e⟩
theorem aux_decl_445 (e : W.F →+* W.F) (c : ∀ a ∈ aux_sym_2745 W.F O, e a ∈ aux_sym_2745 W.F O) (f : ∀ i l, e (W.f i l) = W.f i l) (h : a ∈ W.aux_sym_5530 (W.Z O i)) :
    e a ∈ W.aux_sym_5530 (W.Z O i) := mem_of_ring_hom_lem_18 e (aux_sym_3820 (S := (W.aux_sym_5530 (W.Z O i)).comap e) (fun a m => aux_le_lem_7668 (le_sup_left (a := aux_sym_2745 _ _) (c a m)))
      fun l => Subring.mem_comap.2 (aux_le_lem_7668 ((f i l).symm ▸ aux_mem_lem_1974 l))) h
theorem aux_sym_2834 (t : W.AuxStruct247 σ u Ψ) (h : AuxNs399 V σ) : ∀ a ∈ aux_sym_2745 W.F V.toSubring, Ψ a ∈ aux_sym_2745 W.F V.toSubring ∧ Ψ.symm a ∈ aux_sym_2745 W.F V.toSubring := by
  intro a n
  obtain ⟨c, m, rfl⟩ := alg_hom_iff_lem_22.1 n
  refine ⟨t.cs c (aux_sym_273 σ c) rfl ▸ aux_sym_3826 ((h _ (aux_lem_19041 c)).2 m), ?_⟩
  rw [← t.cs (aux_sym_273 σ.symm c) c (σ.apply_symm_apply _).symm, Ψ.symm_apply_apply]
  exact aux_sym_3826 ((aux_lem_8485 h _ (aux_lem_19041 c)).2 m)

variable (A : W.AuxNs5052 H N)
include A
theorem of_complex_lem_130 {a : ℂ} (h : a ∈ K) : IsAlgebraic ℚ a := have := A.fin.1; (Algebra.IsAlgebraic.isAlgebraic (⟨a, h⟩ : K)).algHom K.val
theorem aux_lem_18661 (P : W.AuxNs635 N v) (h : AuxNs399 v.V σ) : aux_sym_34 K σ := by
  have : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m n => sub_eq_zero.1 (congrArg Subtype.val (aux_lem_465 (R := v.V) (p := p) P.pr.2.2.1.toIsHausdorff
    (a := ⟨_, sub_mem ((h _ (of_complex_lem_130 A m)).2 n) n⟩) fun k => by
      obtain ⟨z, e⟩ := approx P k a m n
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      exact ⟨⟨_, sub_mem ((h _ (of_complex_lem_130 A (div_mem (sub_mem m (intCast_mem _ z)) (pow_mem (natCast_mem _ p) k)))).2 e) e⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (this a m) fun n => inv_injective ((map_inv₀ σ a).symm.trans (this _ (inv_mem m) n))
theorem aux_lem_11557 (e : W.S j ≤ S) (h : W.auxDef_241 S σ) : aux_sym_34 K σ := fun a m => by
  have := A.fin.1
  have : NumberField K := {}
  have q : ∀ b : 𝓞 K, σ (b : K) = (b : K) := fun b => let ⟨c, x, _, z⟩ := A.aux_sym_10288 b; x ▸ h c (z ▸ e (A.aux_mem_lem_64 b))
  obtain ⟨b, c, -, x⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = ((b : K) : ℂ) / (c : K) from (congrArg Subtype.val x).symm, map_div₀, q, q]
theorem aux_lem_19665 (h : aux_sym_34 K σ) (m : y ∈ D.X) : ∃ y' u, C.AuxNs1714 σ y y' u ∧ aux_sym_2711 3 (u 3) 1 := (C.ex 3 σ aux_lem_7786.1 aux_lem_7786.2 (h _ A.fin.2.1)).1 y m
theorem aux_eq_lem_5714 (h : aux_sym_34 K σ) (t : W.AuxStruct247 σ u Ψ) (a : 𝓞 K) : Ψ (W.κ a) = W.κ a := by
  obtain ⟨c, x, -, z⟩ := A.aux_sym_10288 a
  rw [z]; exact t.cs c c (by rw [x, h _ (a : K).2])
theorem aux_lem_32682 (h : aux_sym_34 K σ) (t : W.AuxStruct247 σ u Ψ) : W.S j ≤ Ψ.toRingHom.eqLocus (.id _) :=
  A.aux_sym_9409.2 ⟨⟨aux_eq_lem_5714 A h t, t.fx _⟩, (map_inv₀ Ψ _).trans (congrArg _ (map_natCast Ψ N)), (map_inv₀ Ψ _).trans (congrArg _
    (aux_lem_80 (S := Ψ.toRingHom.eqLocus (.id _)) (aux_eq_lem_5714 A h t) (t.fx _) _))⟩
theorem aux_lem_8405 (h : aux_sym_34 K σ) (L : AuxNs1460 M) (m : a ∈ W.AuxNs34 M) (r : a ∈ aux_sym_7723 W M σ) : W.aux_sym_8668 σ M 1 a a := fun y y' u z k c e => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u h k
  have := (t.lv M L a).2 m y y' u z k aux_sym_6933 e
  rwa [aux_iff_lem_1878.1 r Ψ y y' u k c t] at this
theorem aux_lem_2419 (L : AuxNs1460 M) (m : a ∈ W.AuxNs34 M) (r : W.aux_sym_8668 σ M 1 a a) : a ∈ aux_sym_7723 W M σ := aux_iff_lem_1878.2 fun Ψ y y' u k c t => by
  obtain ⟨b, rfl⟩ := Ψ.surjective a
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => ?_)
  obtain ⟨x', w, k', c'⟩ := aux_exists_lem_121 k L.1 L.2 e.1
  exact σ.injective ((r x x' w z k' (aux_lem_30736 c' c) e).aux_lem_361 ((t.lv M L b).2 ((t.lv M L b).1.1 m) x x' w z' k' c' e'))
variable (P : W.AuxNs635 N v)
include P
theorem aux_lem_18128 (e : W.S j ≤ S) (h : W.auxDef_241 S σ ∨ AuxNs399 v.V σ) : aux_sym_34 K σ := h.elim (aux_lem_11557 A e) (aux_lem_18661 A P)
theorem aux_lem_23343 (r : W.aux_decl_14 v.V M j S) (ST : S ≤ T) (aux_sym_4369 : (inclusion ST).Etale) (o : W.AuxNs231 v.V.toSubring M (W.i j) T)
    (g : ∀ σ, W.auxDef_241 T σ ∨ AuxNs399 v.V σ → S ≤ aux_sym_7723 W M σ → T ≤ aux_sym_7723 W M σ) : W.aux_decl_14 v.V M j T :=
  ⟨r.le.trans ST, of_ring_hom_lem_235 r.aux_sym_4369 aux_sym_4369, r.full.trans (sup_le_sup_right ST _), o, fun σ => ⟨fun h => (r.aux_sym_6944 σ).1 fun c m => h c (ST m),
    fun h _ m => aux_lem_8405 A (aux_lem_18128 A P (r.le.trans ST) h) o.1 (o.2.1 m) (g σ h (fun a n => aux_lem_2419 A o.1 (r.aux_sym_10587.2.1 n)
      ((r.aux_sym_6944 σ).2 (h.imp_left fun h c m => h c (ST m)) a n)) m)⟩⟩
theorem aux_lem_20119 (r : W.aux_decl_14 v.V M j S) (m : b ∈ S) (n : b ≠ 0) : W.aux_decl_14 v.V M j (aux_sym_7481 S b m) :=
  aux_lem_23343 A P r (aux_le_lem_1737 m) (aux_lem_30390 m n rfl _) (aux_lem_3903 r.aux_sym_10587 (aux_le_lem_1737 m) (aux_le_lem_1628 m n r.aux_sym_10587.2.1 (aux_mem_lem_2270 (r.aux_sym_10587.2.1 m))) (r.aux_sym_10587.2.1 m) n
    (aux_le_lem_7668 (le_sup_left (a := S) m)) (aux_le_lem_7668 (le_sup_left (a := aux_sym_7481 S b m) (aux_mem_lem_368 m))) fun _ e i => aux_le_lem_1628 m n ((le_sup_left.trans aux_le_lem_7668).trans e) i)
    fun _ _ e => aux_le_lem_1628 m n e (aux_mem_lem_541 (e m))
omit A in
theorem aux_sym_6251 : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := v.V) ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_left 3))
  exact (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left
    fun h => v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right h))))
theorem aux_lem_18356 : W.aux_decl_14 v.V 3 j (W.S j) :=
  ⟨le_rfl, .of_bijective Function.bijective_id, (P.aux_sym_2804 _).trans A.aux_le_lem_1309, ⟨aux_lem_7786, A.aux_le_lem_10060 dvd_rfl, _, A.aux_le_lem_10060 dvd_rfl (A.aux_mem_lem_1720 j), (A.gen j).2.1,
    aux_le_lem_7668 (le_sup_left (a := W.S j) (A.aux_sym_9409.1 le_rfl).2.2), fun a m => by
      obtain ⟨n, e⟩ := (le_sup_left.trans (A.eq_of_complex_lem_124 v.V (aux_sym_6251 P)).le) m
      exact ⟨n, by rw [pow_succ', mul_assoc]; exact aux_le_lem_7668 (mul_mem (A.mem_of_complex_lem_158 v.V) e)⟩⟩,
  fun σ => ⟨fun h => let ⟨y, m, _⟩ := A.den ∅; ⟨y, aux_lem_19665 A (aux_lem_11557 A le_rfl h) m⟩, fun h _ m => aux_lem_8405 A (aux_lem_18128 A P le_rfl h) aux_lem_7786
    (A.aux_le_lem_10060 dvd_rfl m) (aux_iff_lem_1878.2 fun _ _ _ _ _ _ t => aux_lem_32682 A (aux_lem_18128 A P le_rfl h) t m)⟩⟩
end aux_sym_6671.aux_sym_2206.aux_sym_9640
