import Proofs.IntermediateField.IntermediateFieldMvpolySubgroup2
import Proofs.MvPolynomial.MvpolyPolyMatrixEq88
import Proofs.MvPolynomial.MvpolySubgroupComplex5
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.AuxNs6415.IntermediateFieldMvpolyNs65
open aux_sym_6671 K AuxNs6211
open MvPolynomial hiding funext
variable {r m n b : ℕ}

theorem aux_decl_247 {𝒯 : Finset (Finset (Fin r))} {Y : Set (Fin r → ℂ)} {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (B : aux_sym_6058 b)
    (l : r + m + n ≤ b) (d : aux_sym_7604 b (· ∈ Y)) (p : AuxNs30 b Φ) :
    aux_sym_7604 (A 1 b) fun z : (Fin m → ℂ) × ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin n) → ℂ) => ∃ (c c' : ℂ) (x : Fin r → ℂ), c ≠ 0 ∧ c' ≠ 0 ∧
      x ∈ Y ∧ (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * (c * z.1 a) →
        eval w Φ = 0) ∧ ∀ q i, z.2 (q, .inl i) = c' * (x q.1 * x i) := by
  have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨show r ≤ b by omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) m 0 := ⟨show m ≤ b by omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) d).comp
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 B) p
  exact aux_lem_3209 B
theorem aux_lem_4387 (lv : aux_sym_6671.F.aux_sym_3085) (de : auxDef_13631) : complexDef_301 := by
  rintro D M k r θ 𝒯 - - bs wt j N m u Γ o Φ b B l d aux_sym_6886 ⟨-, -, -, -, tr⟩ ⟨aux_sym_4184, -⟩
  have lw : ∀ γ ∈ D.aux_sym_5807 M, ∀ y ∈ D.X, θ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have aux_sym_638 : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, AuxNs6211.ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ j • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (aux_sym_4184 y v s s0)).1
  refine P.aux_lem_13039 (?_ : aux_sym_7604 (A 1 b) _) ((aux_sym_10768 B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨v, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨c, c', _, c0, c1, ⟨y, hy, t, t0, rfl⟩, h, h'⟩ := aux_decl_247 (n := 0) B (by omega) d aux_sym_6886 _ _ _ _ e
    ⟨s⁻¹, s', _, inv_ne_zero s0, s1, ⟨y, hy, 1, one_ne_zero, rfl⟩, fun w a a' => by
      refine .trans ?_ ((aux_sym_638 y hy 1 one_ne_zero (s⁻¹ • s • u y o)).2 ⟨o, by rw [inv_smul_smul₀ s0, one_pow, one_smul]⟩
        fun a => w (.inr (some a)))
      refine congrArg (eval · Φ) (funext fun c => ?_)
      rcases c with i | _ | i
      exacts [a i, a', rfl], fun q i => by simp [aux_sym_529]⟩
  obtain ⟨q, hq⟩ := (aux_sym_638 y hy t t0 (c • v)).1 fun x => h (Sum.elim (t • θ y) fun o => o.elim (x ⬝ᵥ (c • v)) x) (fun _ => rfl) rfl
  obtain ⟨γ, g, f⟩ := tr q
  have mm := aux_sym_10665.P.aux_sym_9938 (((lv D M).1 γ).1 g).1 hy
  have w : D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ k ≠ 0 := fun z => bs.model.ne _ mm (by rw [lw γ g y hy, z, zero_smul])
  refine ⟨aux_sym_47 γ y, mm, _, _, mul_ne_zero (mul_ne_zero (inv_ne_zero c0) (pow_ne_zero j t0)) (inv_ne_zero (pow_ne_zero j w)),
    mul_ne_zero (inv_ne_zero (mul_ne_zero w w)) (mul_ne_zero c1 (mul_ne_zero t0 t0)), Prod.ext ?_ (funext fun ⟨p, i⟩ => ?_)⟩
  · show v = (_ : ℂ) • u (aux_sym_47 γ y) o
    rw [f y hy, pow_mul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero j w), mul_smul]
    exact (eq_inv_smul_iff₀ c0).2 hq
  rcases i with i | i
  · refine (h' p i).trans ?_
    show c' * (t * θ y p * (t * θ y i)) = _ * (θ (aux_sym_47 γ y) p ^ 1 * θ (aux_sym_47 γ y) i)
    rw [lw γ g y hy, mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero w w)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact i.elim0

theorem aux_decl_328 {κ ι : Type} [Fintype κ] [Fintype ι] {Y : Set ((κ → ℂ) × (ι → ℂ))} {a : Fin r × Fin r → MvPolynomial κ ℂ} (B : aux_sym_6058 b)
    (l : Fintype.card κ + Fintype.card ι + r + n ≤ b) (d : aux_sym_7604 b (· ∈ Y)) (p : ∀ m, AuxNs30 b (a m)) :
    aux_sym_7604 (A 1 b) fun z : (Fin r → ℂ) × (ι → ℂ) => ∃ (c : ℂ) (v : κ → ℂ), c ≠ 0 ∧ (v, z.2) ∈ Y ∧
      ∀ m, eval v (a m) = c * (z.1 m.1 * z.1 m.2 ^ n) := by
  classical
  have : aux_sym_2733 (aux_sym_4813 B) (Fintype.card κ) 0 := ⟨by change _ ≤ b; omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) (Fintype.card ι) 0 := ⟨by change _ ≤ b; omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨show r ≤ b by omega⟩
  have : aux_sym_2733 (aux_sym_4813 B) n 0 := ⟨show n ≤ b by omega⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) d).comp
  have := fun m => aux_sym_360.aux_sym_1783 (s := aux_sym_4813 B) (p m)
  exact aux_lem_3209 B
theorem aux_sym_9415 : complexCardDef_8 := fun D κ ι _ _ r η θ' Θ k l a Z b c B n p d => by
  refine P.aux_lem_13039 (?_ : aux_sym_7604 (A 1 b) _) ((aux_sym_10768 B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨x, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have s2 := pow_ne_zero (l + 1) s0
  obtain ⟨f, v, aux_sym_1305, ⟨y, hy, s, s', s0, s1, q⟩, h⟩ := aux_decl_328 (Y := {w | complexDef_366 D.X η Z w}) B n d p _ _ _ _ e
    ⟨_, η y, mul_ne_zero (inv_ne_zero s2) t0, ⟨y, hy, 1, s', one_ne_zero, s1, Prod.ext (one_smul _ _).symm rfl⟩, fun m => (congrFun ht m).trans (by
      show t * (Θ y m.1 * Θ y m.2 ^ l) = _ * (s * Θ y m.1 * (s * Θ y m.2) ^ l)
      rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ s2]
      ring)⟩
  obtain ⟨rfl, rfl⟩ : v = s • η y ∧ z = s' • Z y := Prod.ext_iff.1 q
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have k' : ∀ i j, s ^ k * (t * (Θ y i * Θ y j ^ l)) = f * (x i * x j ^ l) := fun i j => by
    have := h (i, j)
    rw [aux_sym_2832.aux_lem_5346 (c.hom.2 _)] at this
    exact (congrArg (s ^ k * ·) (congrFun ht (i, j))).symm.trans this
  obtain ⟨j, aux_sym_3336⟩ : ∃ j, Θ y j ≠ 0 := Function.ne_iff.1 (c.inv y hy).1
  have aux_sym_7167 := pow_ne_zero l aux_sym_3336
  have x0 := mul_ne_zero aux_sym_1305 (right_ne_zero_of_mul (right_ne_zero_of_mul
    ((k' j j).symm.trans_ne (mul_ne_zero (pow_ne_zero k s0) (mul_ne_zero t0 (mul_ne_zero aux_sym_3336 aux_sym_7167))))))
  refine ⟨y, hy, _, s', mul_ne_zero (inv_ne_zero x0) (mul_ne_zero (mul_ne_zero (pow_ne_zero k s0) t0) aux_sym_7167), s1,
    Prod.ext (funext fun i => ?_) rfl⟩
  show x i = _ * Θ y i
  rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ x0]
  linear_combination -k' i j

theorem aux_sym_8374 (fl : K.auxDef_9620) (aux_sym_1298 : K.ringHomComplexNormDef) : aux_sym_2533 := fun b B => by
  obtain ⟨-, -, ξ, a1, -, a2, a3, -⟩ := fl _ {z | aux_sym_1701 ((aux_sym_10768 B).aux_sym_326 3) z} ((aux_sym_10768 B).aux_sym_8675 3) fun _ h => h
  have aux_sym_3452 := AuxNs924.aux_le_lem_2368 9 b
  refine ⟨ξ, fun z h => a2.ge (IntermediateField.subset_adjoin _ _ (AuxNs924.aux_sym_8505 h (AuxNs924.aux_le_lem_2368 3 b))), fun n L J r θ Γ ζ h => ?_⟩
  obtain ⟨f, p0, p1, p2⟩ := h.alg
  obtain ⟨𝓔, 𝓧, e1, e2⟩ := h.eqn
  have aux_sym_1009 := fun G : MvPolynomial (Fin r) ℂ => aux_sym_6412.aux_sym_1009 (c := (aux_sym_10768 B).aux_sym_326 4) (G := G) aux_sym_1298 a3 (aux_sym_5 (aux_sym_10768 B) _ 9) (aux_sym_5 (aux_sym_10768 B) _ 9)
  have : ∀ f : MvPolynomial (Option (Fin r)) ℤ, aux_sym_1601 b f → ∃ H : MvPolynomial (Option (Fin r)) ℤ, aux_sym_1601 (A 9 b) H ∧
      ∀ x, aeval (fun o => o.elim ξ x) H = 0 ↔ aeval (fun o => o.elim ζ x) f = 0 := fun f u =>
    let ⟨G, aux_sym_1323, aux_sym_1492⟩ := Q.H.aux_sym_238 B h.card (AuxNs6332.AuxNs5707.of_mvpoly_aeval_lem_12 B p0 p1 p2) u
    (aux_sym_1009 G aux_sym_1323).imp fun _ v => ⟨v.1, fun x => (v.2 x).trans (by rw [aux_sym_1492])⟩
  choose! H h1 h2 using this
  refine ⟨h.card.trans aux_sym_3452, h.form.imp fun _ u => ⟨u.1, u.2.1.trans aux_sym_3452, u.2.2⟩, h.ne, h.sep,
    aux_sym_6412.aux_sym_8209 (AuxNs924.aux_sym_8505 a1 ((aux_sym_10768 B).up (i := 4) (j := 9))), H '' 𝓔, H '' 𝓧, ?_, e2.trans (Set.ext fun x => ?_)⟩
  · rintro _ (⟨f, u, rfl⟩ | ⟨f, u, rfl⟩)
    exacts [h1 f (e1 f (Or.inl u)), h1 f (e1 f (Or.inr u))]
  simp only [Set.mem_setOf_eq, Set.forall_mem_image, Set.exists_mem_image]
  exact and_congr (forall₂_congr fun f u => (h2 f (e1 f (Or.inl u)) x).symm)
    (exists_congr fun f => and_congr_right fun u => (h2 f (e1 f (Or.inr u)) x).not.symm)

end aux_sym_4729.AuxNs6415.IntermediateFieldMvpolyNs65
