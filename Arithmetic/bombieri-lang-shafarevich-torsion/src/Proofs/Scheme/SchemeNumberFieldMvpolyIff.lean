import Proofs.Scheme.SchemeNumberFieldMvpoly
import Proofs.NumberField.NumberFieldMvpolyMatrix48
import Proofs.General.AuxModule4

namespace AuxNs4304

open SchemeGaloisNs NumberField MvPolynomial AuxNs2092.K aux_sym_1701

variable {K : AuxStruct297} {B : AuxNs4256 K} {ι F : Type} [Field F] {c : AuxNs6103 B.X ι} {R : Subring F}

theorem AuxNs6103.AuxNs2941.aux_sym_372 {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.AuxNs2941 P x) : c.AuxNs2941 P y ↔ ∃ a : Fˣ, y = a • x :=
  AuxStruct9.aux_sym_6738.smul ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem AuxNs6103.AuxNs2941.aux_sym_188 {e : aux_sym_4014 →+* ℂ} {P : aux_sym_3628 B (e.comp (algebraMap K aux_sym_4014))} {x : ι → ℂ} {y : ι → aux_sym_4014}
    (h : c.AuxNs2941 P.aux_decl_92 x) (hy : ∀ i, e (y i) = x i) : ∃ Q : AuxStruct92 B, c.AuxNs2941 Q.aux_decl_92 y := by
  obtain rfl := funext hy
  exact (AuxStruct9.aux_sym_6738.aux_sym_188 ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (algebraMap K aux_sym_4014) e (P := P.hom) h).imp
    fun _ => And.left

theorem aux_iff_lem_2026 [NumberField K] {w : AuxNs5604 K} (E : AuxNs79 w) (z : K) : z ∈ aux_sym_5398 w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = AuxNs1944.AuxNs5077.aux_decl_50 (E.e.comp (algebraMap K aux_sym_4014)) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ aux_sym_5398 ·) this).to_iff.trans (AuxNs1944.AuxNs5077.norm_iff_lem_20 _)

private theorem alg_hom_norm_lt_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {ε : aux_sym_4014 →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K aux_sym_4014 z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι → aux_sym_4014}
    (int : ∀ i, y i ∈ aux_decl_438 ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K aux_sym_4014).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K aux_sym_4014 π)‖ < 1 := not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z => hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (aux_lem_19938.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (aux_lem_19938.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ => pow_mem (int i) _)

theorem aux_iff_lem_1512 {x : ι → F} {a : Fˣ} : AuxNs48 R (a • x) 1 ↔ AuxNs48 R x (a⁻¹ : Fˣ) := by
  simp [AuxNs48, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {ψ : ι → V (Fin g) → ℂ} {S : Type} [CommRing S]

private theorem aux_lem_157 {q : ℕ} {F : V (Fin g) → ℂ} (h : AuxNs3529 X.Ω X.lattice q F) :
    AuxNs6166 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : aux_sym_9092 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ AuxStruct291 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • aux_sym_5846 l = aux_sym_152 (2 • k • m) := by
    ext <;> simp [aux_sym_152, aux_sym_5846, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem eval_of_mvpoly_complex_lem_12 {q : ℕ} (h : ∀ l, AuxNs3529 X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : AuxNs3529 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(AuxNs6166.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => aux_lem_157 (h l)) fun d hd => ?_).aux_sym_5811,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (aux_sym_152 l) a) • (ψ · (a + aux_sym_152 l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_eq_lem_43 hQ, aux_sym_79, ← zpow_natCast, ← eq_of_complex_lem_414]
    push_cast
    rw [mul_assoc]

private theorem complex_eval_of_mvpoly_lem_6 {q n : ℕ} (h : ∀ i, AuxNs3529 X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) : AuxNs3529 X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, AuxNs3529 X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := eval_of_mvpoly_complex_lem_12 h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (matrixSubmoduleComplexDef_3 X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem eval_of_mvpoly_ring_hom_lem_3 {σ : Γ} (h : ∀ i, AuxNs2310 σ.1 (X.action σ) (ψ i) (ψ i)) {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    AuxNs2310 σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.aux_lem_18120 hp (h i)

end

theorem ne_of_prime_lem_3 {r : ℕ} (hr : r.Prime) (scheme : numberFieldDef_120) (regular : numberFieldLocalRingRingHomDef)
    (iso : numberFieldDef_27) (h_step_14375 : matrixLocalRingSubringDef r) (retract : numberFieldMatrixRingHomDef r) (basis : numberFieldRingHomComplexDef_17)
    (bounded : numberFieldRingHomPrimeDef_6 r) (model : numberFieldSubmoduleRingHomDef) : numberFieldDef_214 (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (aux_sym_4014 →+* ℂ) := ⟨(IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, aux_sym_4978, model⟩ := model K A e
  replace aux_sym_4978 := aux_sym_4978 w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, aux_sym_2932, bal⟩ := retract K e _ k X E.p E.e nd aux_sym_4978 cont
  obtain ⟨aux_sym_6518, -, -, low⟩ := bounded K e _ k X E.p E.e nd aux_sym_4978 cont
  obtain ⟨π, hπ⟩ : ∃ π : (aux_sym_5398 w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (aux_sym_5398 w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) aux_sym_2932.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ aux_sym_4978 cont
    ⟨aux_sym_6518, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : aux_sym_6119 (Fin (dim A)) r := (low 0).2.2.choose
      simpa using (low (a - aux_sym_9366 b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, aux_sym_1139, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.aux_sym_2770 F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := h_step_14375 _ _ k _ X W N Q' Q q n κ _ R m ψ aux_sym_2932 bal (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy aux_sym_5889 gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx aux_sym_5889 => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (aux_sym_1139 P) (aux_sym_1139 P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).aux_sym_372.1 hx) ((co a').aux_sym_372.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (aux_iff_lem_1512.1 aux_sym_5889)).1 a' _ (aux_iff_lem_1512.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).aux_sym_372.2 ⟨_, rfl⟩, aux_iff_lem_1512.2 h⟩
  obtain ⟨a, rfl⟩ := aux_sym_1139 P
  obtain ⟨μ, rfl⟩ := (co a).aux_sym_372.1 hx
  let f := (e.comp (algebraMap K aux_sym_4014)).comp (aux_sym_5398 w).toSubring.subtype
  have form := complex_eval_of_mvpoly_lem_6 b.form f hΦ
  have low : X.AuxNs5239 r ((aux_decl_438 E.e).toSubring.map e) ((f π)⁻¹ • fun a => eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (aux_sym_152 t)).aux_sym_188 hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : SchemeGaloisNs.aux_sym_34 (e '' K)) s, σ.1 (f s) = f s := fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (aux_sym_152 t)) Φ = e (eval₂ ((algebraMap K aux_sym_4014).comp (aux_sym_5398 w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (aux_sym_152 t)) from funext hy, ← RingHom.comp_assoc]
    have lt := alg_hom_norm_lt_of_mvpoly_lem (O := (aux_sym_5398 w).toSubring) (aux_iff_lem_2026 E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => eval_of_mvpoly_ring_hom_lem_3 (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (aux_iff_lem_1512.1 aux_sym_5889)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, eval_eq_of_mvpoly_ring_hom_lem_22 _ hΦ]

end AuxNs4304
