import Proofs.Matrix.MatrixSubmoduleLinearMapEq65
import Proofs.MvPolynomial.MvpolyPolyMatrix172
import Proofs.Matrix.MatrixSubmoduleLinearMap60

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.LT.A aux_sym_4504 aux_sym_4504.K aux_sym_4504.A Complex
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79 aux_sym_10430 auxDef_12172)
variable {p : ℕ}

def aux_sym_7538 (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem aux_lem_11062 (e : Loc p) : Function.Injective (aux_sym_7538 e) := Subtype.val_injective.comp (aux_injective_lem_273 e)
theorem aux_eq_lem_7040 (e : Loc p) (w) : aux_sym_7538 e (e.ringHomDef_149 w) = e.v.σ (aux_sym_7538 e w) := e.hK.1 w.1
theorem aux_mem_lem_902 (e : Loc p) (w) : aux_sym_7538 e w ∈ e.w.V := (e.ι w).2
theorem aux_sym_1952 (k : complexDef_388) {ι a b : Type} [Finite ι] [Finite a] [Finite b] (R : ι → Matrix a b ℂ → Prop) (u : ∀ i M M', R i M → R i M' → M = M')
    (s : ∀ i M (σ : aux_sym_5908), R i M → R i (M.map σ)) : ∃ c, ∀ p (e : Loc p), c < p → ∀ i M, R i M → ∃ M₀ : Matrix a b e.W, M₀.map (aux_sym_7538 e) = M := by
  have : ∀ t : ι × a × b, ∃ c, ∀ M, R t.1 M → ∀ p (e : Loc p), c < p → ∃ w, aux_sym_7538 e w = M t.2.1 t.2.2 := fun t => by
    by_cases! h : ∃ M, R t.1 M
    · obtain ⟨M, h⟩ := h
      obtain ⟨q, f⟩ := aux_sym_8277 fun σ => congrFun₂ (u _ _ _ (s _ _ σ h) h) t.2.1 t.2.2
      exact (k.1 _ (f ▸ isAlgebraic_algebraMap q)).imp fun c g M' h' => u _ _ _ h h' ▸ g
    · exact ⟨0, fun M g => (h M g).elim⟩
  choose c h using this
  obtain ⟨c', g⟩ := Finite.exists_le c
  refine ⟨c', fun p e l i M r => ?_⟩
  choose w f using fun x y => h (i, x, y) M r p e ((g _).trans_lt l)
  exact ⟨of w, Matrix.ext f⟩
theorem eq_of_ring_hom_lem_125 {R R' : Type} [CommRing R] [CommRing R'] {l : ℕ} (φ : R →+* R') (u : Fin l → Rˣ) (w) :
    φ (aux_sym_78 u w) = (aux_sym_78 (fun k => Units.map (φ : R →* R') (u k)) w).1 := by
  change (Units.map (φ : R →* R') _).1 = _
  simp only [aux_sym_78, map_prod, map_zpow]
theorem aux_lem_6610 {R : Type} [CommRing R] {l : ℕ} {φ : R →+* R} {u : Fin l → Rˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (aux_sym_78 u w) = aux_sym_78 u w := by
  rw [eq_of_ring_hom_lem_125, show (fun k => Units.map (φ : R →* R) (u k)) = u from funext fun k => Units.ext (h k)]
theorem eq_of_ring_hom_lem_253 {R R' : Type} [CommRing R] [CommRing R'] {n l : ℕ} (H : AuxNs4060 n l) (φ : R →+* R') (u : Fin l → Rˣ) :
    (aux_sym_2003 H u).map φ = aux_sym_2003 H fun k => Units.map φ (u k) := by simp only [aux_sym_2003, diagonal_map (map_zero φ), eq_of_ring_hom_lem_125]
theorem aux_decl_421 (e : Loc p) : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
theorem aux_sym_111 (w : auxDef_6781) (e : Loc p) {c : ℂ} (m : c ∈ e.K) (z : c ≠ 0) (s : e.v.σ c = c) :
    ∃ (k : ℤ) (u : e.Wˣ), e.ringHomDef_149 u = u ∧ c = aux_sym_7538 e u * p ^ (-k) := by
  have := (w.2 p e).1.1
  obtain ⟨-, pa, aux_sym_4537, -⟩ := aux_sym_8840 w e
  have k : ∀ a : e.W, aux_sym_7538 e a ≠ 0 → ∃ (j : ℕ) (u : e.Wˣ), aux_sym_7538 e a = aux_sym_7538 e u * p ^ j := fun a h => by
    obtain ⟨j, b, f, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := a) (x := p) (fun o => h (o ▸ map_zero _))
      fun o => aux_sym_4537.ne_top (Ideal.span_singleton_eq_top.2 o)
    exact ⟨j, (aux_lem_4324 pa aux_sym_4537 f).unit, by simp [mul_comm]⟩
  obtain ⟨j, u, f⟩ : ∃ (k : ℤ) (u : e.Wˣ), c = aux_sym_7538 e u * p ^ (-k) := (e.W.mem_or_inv_mem ⟨c, m⟩).elim
    (fun h => let ⟨j, u, f⟩ := k ⟨_, h⟩ z; ⟨-j, u, f.trans (by simp)⟩) fun h => by
      obtain ⟨j, u, f⟩ := k ⟨_, h⟩ (inv_ne_zero z)
      exact ⟨j, u⁻¹, inv_injective (f.trans (by simp [mul_comm]))⟩
  refine ⟨j, u, aux_lem_11062 e (mul_right_cancel₀ (zpow_ne_zero (-j) (aux_decl_421 e)) ?_), f⟩
  rw [aux_eq_lem_7040, ← f, ← s, f, map_mul, map_zpow₀, map_natCast]
theorem aux_sym_2124 (e : Loc p) (u : e.Wˣ) (k : ℤ) : e.w.V.valuation (aux_sym_7538 e u * p ^ k) = e.w.V.valuation p ^ k ∧ (aux_sym_7538 e u * p ^ k ∈ e.w.V ↔ 0 ≤ k) := by
  have a : e.w.V.valuation (aux_sym_7538 e u * p ^ k) = e.w.V.valuation p ^ k := by
    rw [map_mul, map_zpow₀, show e.w.V.valuation (aux_sym_7538 e u) = 1 from (e.w.V.valuation_eq_one_iff _).1 (u.isUnit.map e.ι), one_mul]
  exact ⟨a, by rw [← e.w.V.valuation_le_one_iff, a, zpow_le_one_iff_right_of_lt_one₀ ((e.w.V.valuation.pos_iff).2 (aux_decl_421 e)) e.w.lt]⟩
theorem aux_lem_10846 (e : Loc p) {q : ℚ} {j : ℕ} (N : ℕ) (h : (((p ^ j : ℕ) : ℚ) * q).den = 1) (m : (p : ℂ) ^ N * q ∈ e.w.V) :
    (((p ^ N : ℕ) : ℚ) * q).den = 1 := by
  generalize f : ((p ^ N : ℕ) : ℚ) * q = r
  replace m : (r : ℂ) ∈ e.w.V := by simpa [← f] using m
  have p1 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)
  have d : r.den ∣ p ^ j := Int.natCast_dvd_natCast.1 (by
    convert Rat.den_dvd (p ^ N * (((p ^ j : ℕ) : ℚ) * q).num) (p ^ j : ℕ)
    rw [Rat.divInt_eq_div, Int.cast_mul, Rat.coe_int_num_of_den_eq_one h, ← f]
    push_cast
    field_simp)
  refine Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right _ (e.v.hp.1.coprime_iff_not_dvd.2 fun ⟨c, g⟩ => ?_).symm) d
  obtain ⟨a, b, t⟩ := r.isCoprime_num_den
  refine absurd ((aux_sym_2124 e 1 (-1)).2.1 ?_) (by norm_num)
  have t1 : (a * r.num + b * (p * c) : ℂ) = 1 := by rw [g] at t; exact_mod_cast t
  have t2 : (r * (p * c) : ℂ) = r.num := by have := r.mul_den_eq_num; rw [g] at this; exact_mod_cast this
  rw [Units.val_one, map_one, one_mul, _root_.zpow_neg_one, inv_eq_of_mul_eq_one_right (show (p : ℂ) * ((a * r + b) * c) = 1 by linear_combination t1 + a * t2)]
  exact mul_mem (add_mem (mul_mem (intCast_mem _ _) m) (intCast_mem _ _)) (natCast_mem _ _)

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {τ : aux_sym_5046 D.n ℚ} {ν : Fin e.l₀ → ℤ} {u : Fin e.l₀ → e.Wˣ} {h : aux_sym_3583 D.n ℂ}
theorem aux_lem_5108 {T a b c : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {M' : Matrix b c ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i j, M' i j ∈ A) (i j) : (M * M') i j ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem mem_of_matrix_complex_lem_16 {T a b : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {x : b → ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i, x i ∈ A) (i) : (M *ᵥ x) i ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _)
theorem aux_lem_1208 {d} (k : aux_sym_10430 D D d τ) : aux_sym_8736 D.L D.L (aux_decl_38 τ) := aux_iff_lem_1783.2 (B.aux_lem_29620 (Rat.castHom ℂ) k.2.1.1)
variable (e) in
structure AuxStruct23 : Prop where
  w : auxDef_6781
  d : aux_sym_6412 D e.𝔱 e.H₀ e.P₀
  P : ∃ P P' : aux_sym_5046 D.n e.W, aux_sym_4323 e P = e.P₀ ∧ aux_sym_4323 e P' = e.P₀⁻¹
variable (e τ ν u) in
def aux_sym_235 : Prop := (∀ k, e.ringHomDef_149 (u k) = u k) ∧
  aux_decl_38 τ * e.P₀ = e.P₀ * diagonal fun j => aux_sym_7538 e.toLoc (aux_sym_78 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))
theorem aux_sym_3795 {u : Fin e.l → e.Wˣ} (h : ∀ k, e.ringHomDef_149 (u k) = u k) : aux_sym_2003 e.H u ∈ aux_sym_10331 e :=
  ⟨aux_sym_10.aux_sym_10577 u, (eq_of_ring_hom_lem_253 _ _ _).trans (congrArg _ (funext fun k => Units.ext (h k)))⟩
theorem aux_sym_235.fin {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {V ν' u' N} (w : aux_sym_9454 e.H e.H₀ (aux_sym_4323 e F * e.P₀) V) (i : IsUnit e.P₀) (g : aux_sym_235 e τ ν u) (g' : aux_sym_235 e e.δ ν' u') (m : V *ᵥ ν' = e.μ)
    (b : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ (N : ℕ)) :
    ∃ t ∈ aux_sym_10331 e, (p : ℂ) ^ (2 * N) • (aux_sym_4323 e F * aux_decl_38 (τ * e.δ ^ N)) = aux_sym_4323 e (t * aux_sym_2809 p e.H e.μ N (V *ᵥ ν) e.W * F) := by
  refine ⟨_, aux_sym_3795 (u := fun k => aux_sym_78 (u * u' ^ N) (V k)) fun k => aux_lem_6610 (fun k => by simp [g.1, g'.1]) _, ?_⟩
  have k : aux_decl_38 (e.δ ^ N) * e.P₀ = _ := (congrArg (· * _) (map_pow (Rat.castHom ℂ).mapMatrix _ _)).trans (SemiconjBy.pow_right g'.2.symm N).eq.symm
  rw [← Matrix.mul_one (_ • _), ← Matrix.mul_one (aux_sym_4323 e (_ * F)), ← mul_nonsing_inv _ (aux_sym_1904 i), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  rw [aux_eq_lem_12289, Matrix.smul_mul, Matrix.mul_assoc, mul_assoc, k, ← mul_assoc, g.2, mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_smul, aux_sym_561,
    Matrix.mul_assoc (aux_sym_4323 e _) (aux_sym_4323 e F), diagonal_pow, diagonal_mul_diagonal, ← diagonal_smul, aux_sym_2003, aux_sym_2809, diagonal_mul_diagonal,
    show ∀ d, aux_sym_4323 e (diagonal d) = diagonal fun i => aux_sym_7538 e.toLoc (d i) from fun d => diagonal_map (map_zero (aux_sym_7538 e.toLoc))]
  refine of_complex_lem_714.2 fun i j a => ?_
  have aux_sym_8407 := abs_le.1 (b i)
  have aux_sym_6691 := abs_le.1 (aux_sym_8164 e.toAuxStruct242 i)
  have cp : ∀ v, aux_sym_78 (u' ^ N) v = aux_sym_78 u' v ^ N := fun v => (Finset.prod_congr rfl fun k _ => by
    rw [Pi.pow_apply, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]).trans (Finset.prod_pow _ _ _)
  rw [eq_of_matrix_lem_849, ← w i j a, aux_sym_10.aux_eq_lem_4575, cp, map_mul, map_pow, map_natCast, ← zpow_natCast (p : ℂ) (Int.toNat _), Int.toNat_of_nonneg (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [Int.natCast_nonneg N])]
  simp only [Pi.smul_apply, Pi.pow_apply, w.aux_decl_262 a, m, smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow,
    dotProduct_add, dotProduct_smul, sub_eq_add_neg, neg_add, zpow_add₀ (aux_decl_421 e.toLoc), ← zpow_natCast (p : ℂ), ← zpow_natCast ((p : ℂ) ^ (_ : ℤ)),
    ← _root_.zpow_mul]
  push_cast
  rw [neg_mul, mul_comm _ (N : ℤ)]
  ring_nf
namespace AuxStruct23
variable (s : AuxStruct23 e)
include s
theorem aux_sym_6188 {T : Type} [SetLike T ℂ] {A : T} (a : ∀ w, aux_sym_7538 e.toLoc w ∈ A) : (∀ i j, e.P₀ i j ∈ A) ∧ ∀ i j, e.P₀⁻¹ i j ∈ A :=
  let ⟨_, _, b, c⟩ := s.P; ⟨fun _ _ => b ▸ a _, fun _ _ => c ▸ a _⟩
theorem aux_sym_178 : e.P₀.map e.v.σ = e.P₀ ∧ e.P₀⁻¹.map e.v.σ = e.P₀⁻¹ := by
  have a : e.P₀.map e.v.σ = e.P₀ := Matrix.ext e.fix.2.2
  exact ⟨a, (inv_eq_right_inv (by
    conv_lhs => lhs; rw [← a]
    rw [← Matrix.map_mul, s.d.r, Matrix.map_one _ (map_zero _) (map_one _)])).symm⟩
theorem aux_sym_92 {d} (k : aux_sym_10430 D D d τ) (f : ∀ a ∈ e.𝔱, τ *ᵥ a = a) : ∃ ν u, aux_sym_235 e τ ν u := by
  obtain ⟨v, a⟩ := s.d.tor (aux_lem_1208 k) (aux_eq_lem_4216 k) fun x m => M.aux_lem_4604 (W := LinearMap.eqLocus (aux_decl_38 τ).mulVecLin LinearMap.id) (fun t b =>
    funext fun i => ((Rat.castHom ℂ).map_mulVec τ t i).symm.trans (congrArg _ (congrFun (f t b) i))) m
  have b : aux_sym_2003 e.H₀ v = e.P₀⁻¹ * (aux_decl_38 τ * e.P₀) := by rw [a, ← mul_assoc, s.d.aux_sym_4565, one_mul]
  have c := s.aux_sym_6188 (A := e.K) fun w => w.1.2
  choose ν u f g using fun k => (s.d.σ.base.1 k).elim fun i o => by
    have t : (v k : ℂ) = aux_sym_2003 e.H₀ v i i := by rw [aux_sym_2003, diagonal_apply_eq, o, aux_sym_10.aux_eq_lem_6988]
    exact aux_sym_111 s.w e.toLoc (c := v k) (t ▸ b ▸ aux_lem_5108 c.2 (aux_lem_5108 (fun i j => SubfieldClass.ratCast_mem _ _) c.1) i i) (v k).ne_zero (by
      rw [t, ← map_apply (f := e.v.σ), b, Matrix.map_mul, Matrix.map_mul, s.aux_sym_178.1, s.aux_sym_178.2,
        show (aux_decl_38 τ).map e.v.σ = aux_decl_38 τ from Matrix.ext fun i j => map_ratCast e.v.σ (τ i j)])
  refine ⟨ν, u, f, a.trans (congrArg _ (congrArg diagonal (funext fun j => ?_)))⟩
  rw [show v = (fun k => Units.map (aux_sym_7538 e.toLoc) (u k)) * fun k => Units.mk0 _ (aux_decl_421 e.toLoc) ^ (-ν) k from
    funext fun k => Units.ext (by simpa using g k), aux_sym_10.aux_eq_lem_4575, aux_sym_10.aux_eq_lem_4168, eq_of_ring_hom_lem_125]
  simp
variable (g : aux_sym_235 e τ ν u)
include g
theorem int (N : ℕ) : (∀ i j, (p : ℂ) ^ N * τ i j ∈ e.w.V) ↔ ∀ j, e.H₀.wt j ⬝ᵥ ν ≤ N := by
  have c := s.aux_sym_6188 (aux_mem_lem_902 e.toLoc)
  have k := congrArg ((p : ℂ) ^ N • ·) g.2
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at k
  have v : ∀ j, ((p : ℂ) ^ N • fun j => aux_sym_7538 e.toLoc (aux_sym_78 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) j ∈ e.w.V ↔ e.H₀.wt j ⬝ᵥ ν ≤ N :=
    fun j => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← zpow_natCast, ← zpow_add₀ (aux_decl_421 e.toLoc), (aux_sym_2124 _ _ _).2, ← sub_eq_add_neg, sub_nonneg]
  simp only [← v]
  generalize ((p : ℂ) ^ N • fun j => aux_sym_7538 e.toLoc (aux_sym_78 u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) = d at k
  refine ⟨fun a j => ?_, fun a => show ∀ i j, ((p : ℂ) ^ N • aux_decl_38 τ) i j ∈ e.w.V from ?_⟩
  · rw [← diagonal_apply_eq d, ← one_mul (diagonal d), ← s.d.aux_sym_4565, mul_assoc, ← k]
    exact aux_lem_5108 c.2 (aux_lem_5108 (M := (p : ℂ) ^ N • aux_decl_38 τ) a c.1) j j
  · rw [← mul_one (_ • _), ← s.d.r, ← mul_assoc, k]
    exact aux_lem_5108 (aux_lem_5108 c.1 fun i j => by rw [diagonal_apply]; split_ifs; exacts [a i, zero_mem _]) c.2
theorem aux_decl_130 {d} (k : aux_sym_10430 D D d τ) : aux_sym_235 e τ⁻¹ (-ν) u⁻¹ := by
  refine ⟨fun j => congrArg (fun x : e.Wˣ => x⁻¹.1) (Units.ext (g.1 j) : Units.map (e.ringHomDef_149 : e.W →* e.W) (u j) = u j), ?_⟩
  rw [← one_mul (_ * diagonal _), ← aux_eq_lem_10626 k, mul_assoc, ← mul_assoc (aux_decl_38 τ), g.2, mul_assoc, diagonal_mul_diagonal]
  refine congrArg _ ((mul_one _).symm.trans (congrArg _ (diagonal_one.symm.trans (congrArg _ (funext fun j => ?_)))))
  rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, ← aux_sym_10.aux_eq_lem_4575, mul_inv_cancel, ← zpow_add₀ (aux_decl_421 e.toLoc)]
  simp [aux_sym_78]
theorem aux_sym_2926 {N : ℕ} (k : aux_sym_10430 D D (p ^ N) τ) (j) : |e.H₀.wt j ⬝ᵥ ν| ≤ N := by
  have a := (s.int g N).1 fun i j => by
    obtain ⟨A, f⟩ := (aux_iff_lem_2089.1 k).2.2.2.2.1
    rw [show (p : ℂ) ^ N * τ i j = A i j by exact_mod_cast (congrFun₂ f i j).symm]
    exact intCast_mem _ _
  obtain ⟨i, f⟩ := aux_sym_10.aux_sym_2786 s.d.σ j
  exact abs_le'.2 ⟨a j, aux_sym_10.aux_eq_lem_16109 f ν ▸ a i⟩
theorem aux_decl_212 {N j : ℕ} (k : aux_sym_10430 D D (p ^ j) τ) (b : ∀ j, |e.H₀.wt j ⬝ᵥ ν| ≤ N) : aux_sym_10430 D D (p ^ N) τ :=
  let ⟨_, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_iff_lem_2089.1 k
  aux_iff_lem_2089.2 ⟨pow_pos e.v.hp.1.pos _, a1, a2, a3, aux_sym_10118.1 fun i j => aux_lem_10846 e.toLoc N (aux_sym_10118.2 aux_sym_6438 i j) ((s.int g N).2 (fun j => (abs_le'.1 (b j)).1) i j),
    aux_sym_10118.1 fun i j => aux_lem_10846 e.toLoc N (aux_sym_10118.2 aux_sym_6135 i j) ((s.int (s.aux_decl_130 g k) N).2 (fun j => dotProduct_neg _ ν ▸ (abs_le'.1 (b j)).2) i j)⟩
variable (t : AuxNs6498.AuxNs104 e.w e.𝔱 3 h τ) (m : h ∈ aux_sym_13 e.𝔱)
include t m
theorem val {j} {k : ℤ} (a : aux_decl_274 e.H₀ j (e.P₀⁻¹ *ᵥ h) = k) : e.H₀.wt j ⬝ᵥ ν = -k := by
  have := t.2.2.2 (e.P₀ *ᵥ aux_sym_8738 j) k _ (fun z => aux_ne_zero_lem_291 (by rw [← s.d.aux_sym_326 (aux_sym_8738 _), z, mulVec_zero]))
    (by rw [← s.d.aux_sym_9299 h, ← complex_eq_lem_416, ← s.d.aux_decl_389, aux_eq_lem_7534 (s.d.aux_sym_741 m), mulVec_smul, a]) (by rw [mulVec_mulVec, g.2, ← mulVec_mulVec, aux_sym_10.aux_eq_lem_11262, mulVec_smul])
  rw [(aux_sym_2124 _ _ _).1] at this
  exact neg_eq_iff_eq_neg.1 (zpow_right_injective₀ ((e.w.V.valuation.pos_iff).2 (aux_decl_421 e.toLoc)) e.w.lt.ne this)
theorem aux_sym_90 (z : ∀ x, (∀ y ∈ D.X, D.aux_sym_905 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) : auxDef_12172 e.w D τ := fun x a => by
  have c := s.aux_sym_6188 (aux_mem_lem_902 e.toLoc)
  have k : ∀ x, (∀ i, (e.P₀ *ᵥ x) i ∈ e.w.V) ↔ ∀ i, x i ∈ e.w.V := fun x => ⟨fun b => s.d.aux_sym_326 x ▸ mem_of_matrix_complex_lem_16 c.2 b, mem_of_matrix_complex_lem_16 c.1⟩
  have o := congrArg (e.P₀⁻¹ *ᵥ ·) (z x a)
  simp only [← complex_eq_lem_416, s.d.aux_decl_389.aux_decl_130 s.d.r _ _, mulVec_zero] at o
  rw [← s.d.aux_sym_9299 x, mulVec_mulVec _ (aux_decl_38 τ), g.2, ← mulVec_mulVec _ e.P₀, k, k]
  refine forall_congr' fun j => ?_
  rw [mulVec_diagonal]
  rcases mul_eq_zero.1 ((aux_sym_422 (s.d.aux_sym_741 m) _ j).symm.trans (congrFun o j)) with b | b
  · rw [s.val g t m (k := 0) (b.trans Int.cast_zero.symm), neg_neg, zpow_zero, mul_one]
    exact ⟨mul_mem (aux_mem_lem_902 _ _), fun f => by
      have := mul_mem (aux_mem_lem_902 _ (aux_sym_78 u (e.H₀.wt j))⁻¹.1) f
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at this⟩
  · rw [b, mul_zero]
end AuxStruct23
theorem eq_of_matrix_det_lem_53 {n N} {L : MatrixSumStruct n} (k : (aux_sym_9261 L ℂ).det ≠ 0) {Q : Matrix (Fin N) (Fin n) ℂ} {S S' : Matrix (Fin n) (Fin N) ℂ} (a : Q * S = 1)
    (a' : Q * S' = 1) (c : AuxStruct245 L (S * Q)) (c' : AuxStruct245 L (S' * Q)) : S = S' := by
  have := AuxStruct245.aux_sym_256 k (fun y => (c y).sub_left (c' y)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, a, a', Matrix.one_mul, sub_self])
  rw [← Matrix.mul_one S, ← a', ← Matrix.mul_assoc, sub_eq_zero.1 this, Matrix.mul_assoc, a', Matrix.mul_one]
theorem aux_lem_22595 {a b : Type} : Function.Injective (aux_sym_4323 e (a := a) (b := b)) := Matrix.map_injective (aux_lem_11062 e.toLoc)
theorem AuxStruct23.aux_sym_255 (s : AuxStruct23 e) {E V} (f : aux_sym_2504 e.toAuxStruct242 D.y₀ E) (q : AuxNs1334 e.H e.H₀ (E * e.P₀)) (w : aux_sym_9454 e.H e.H₀ (E * e.P₀) V) :
    (aux_sym_10430 D D p e.δ ∧ auxDef_12172 e.w D e.δ) ∧ ∃ ν u, aux_sym_235 e e.δ ν u ∧ V *ᵥ ν = e.μ := by
  have t := e.aux_sym_9828.aux_sym_7902
  obtain ⟨j, k⟩ := t.1
  obtain ⟨ν, u, g⟩ := s.aux_sym_92 k t.2.1
  have m := s.d.aux_sym_3129 I
  refine ⟨⟨(congrArg (aux_sym_10430 D D · e.δ) (pow_one p)).mp (s.aux_decl_212 g k fun j => ?_), s.aux_sym_90 g t m fun x a => ?_⟩, ν, u, g, aux_eq_lem_12124 e.hH.1 fun i => ?_⟩
  · obtain ⟨z, a, b⟩ := LT.aux_sym_7358 D.mem (x := e.P₀ *ᵥ aux_sym_8738 j) (fun z => aux_ne_zero_lem_291 (by rw [← s.d.aux_sym_326 (aux_sym_8738 _), z, mulVec_zero])) (by
      rw [← s.d.aux_sym_9299 (aux_sym_135 _), ← complex_eq_lem_416, ← s.d.aux_decl_389, aux_eq_lem_7534 (s.d.aux_sym_741 (M.aux_sym_3800 e.aux_sym_7269.1.2.2)), mulVec_smul])
    rwa [s.val g t m (k := -z) (by rw [mulVec_smul, map_smul, b, smul_eq_mul, ← mul_assoc]; simp), neg_neg]
  · rw [aux_sym_8511, smul_mulVec]
    exact (congrArg _ (a _ e.aux_sym_7269.1.1)).trans (smul_zero _)
  · obtain ⟨j, a⟩ := q.row i
    rw [← w.aux_decl_262 a, s.val g t m (k := -(e.H.wt i ⬝ᵥ e.μ)) (by
      rw [q.aux_sym_6188 (s.d.aux_sym_741 m) a, ← mulVec_mulVec, s.d.aux_sym_9299, Int.cast_neg, ← (f.co (s.d.mem_of_matrix_complex_lem_3 q (s.d.aux_sym_3129 _))).2, neg_smul, mulVec_neg, map_neg, neg_neg]), neg_neg]

theorem aux_sym_4369 (w : auxDef_6781) (k : complexDef_388) (ap : AuxNs3054) : aux_sym_3121 := fun D C g aux_sym_10991 => by
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (AuxNs1334 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (AuxNs1334 g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.aux_lem_361 a'.1 hb a.2 a'.2
  have aux_sym_8753 : ∀ (t : Fin g.l → _) Q (σ : aux_sym_5908), (AuxNs1334 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → AuxNs1334 g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, h₁⟩ := aux_sym_1952 k _ u1 aux_sym_8753
  obtain ⟨c₂, h₂⟩ := aux_sym_1952 k (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (AuxNs1334 g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ AuxStruct245 g.H₀.L (S * Q))
    (fun t S S' ⟨Q, a, c, d⟩ ⟨Q', a', c', d'⟩ => by obtain rfl := u1 t Q Q' a a'; exact eq_of_matrix_det_lem_53 (aux_sym_5284 a.1.σ₀) c c' d d')
    fun t S σ ⟨Q, a, c, d⟩ => ⟨_, aux_sym_8753 t Q σ a, by rw [← Matrix.map_mul, c, Matrix.map_one _ (map_zero _) (map_one _)],
      by rw [← Matrix.map_mul]; exact d.map σ⟩
  obtain ⟨c₃, -, h₃⟩ := ap D C g aux_sym_10991
  refine ⟨c₁ + c₂ + c₃ + 1, by omega, fun p _ e u l => ?_⟩
  have s : AuxStruct23 e := ⟨w, aux_lem_18882 D C e.toAuxStruct292, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.aux_sym_9828.aux_sym_6874
  obtain ⟨a, ha, x, E, on⟩ := e.fld_1150.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.aux_sym_1319 aux_lem_11731 ((aux_iff_lem_1748 (s := e.toAuxStruct242)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.aux_decl_349
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : aux_sym_4323 e (Q * P') = g * E := by rw [aux_sym_561, p2, show aux_sym_4323 e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (aux_sym_8753 t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := aux_sym_10.aux_lem_3476 (aux_sym_5889 e.hH.1).1.toAuxStruct77 g1
  have hE : E = g' * aux_sym_4323 e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 aux_sym_8753
  generalize Q * P' = F at *
  obtain ⟨V, aux_sym_5312⟩ := q.aux_sym_5312
  obtain ⟨dl, ν', u', aux_sym_1464, mu⟩ := s.aux_sym_255 f q aux_sym_5312
  refine ⟨⟨aux_iff_lem_1748.2 f, aux_lem_22595 ?_, fun a m => s.d.mem_of_matrix_complex_lem_3 q (M.aux_sym_3800 (aux_sym_7515 m))⟩, ⟨P * S, aux_lem_22595 ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν aux_sym_2926 => ?_⟩
  · rw [Matrix.map_mul, s.aux_sym_178.1] at sF
    rw [← Matrix.mul_one (aux_sym_4323 e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => aux_eq_lem_7040 _ _
  · rw [aux_sym_561, aux_sym_561, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (aux_sym_7538 e.toLoc)) (map_one (aux_sym_7538 e.toLoc))).symm
  · have c := cd.aux_sym_4629 s.d.aux_decl_389 s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [aux_sym_561, aux_sym_561, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (aux_sym_7538 e.toLoc) * aux_sym_4323 e F)
    generalize e.P₀ * S.map (aux_sym_7538 e.toLoc) = T at *
    have k : ∀ d β, aux_sym_10430 D D d β → T * aux_sym_4323 e F * aux_decl_38 β * (T * aux_sym_4323 e F) = T * aux_sym_4323 e F * aux_decl_38 β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (eq_zero_of_complex_lem_74 hk ((f.ker ((T * aux_sym_4323 e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have aux_sym_5336 := k _ _ (aux_lem_3587 one_pos)
    have aux_sym_5555 := k _ _ hk
    have aux_sym_3657 := k _ _ (aux_lem_33225 hk)
    rw [aux_eq_lem_8533, mul_one] at aux_sym_5336
    generalize T * aux_sym_4323 e F = π at *
    have := AuxStruct245.aux_sym_256 (det_ne_zero_lem_7 D.mem) (fun y => (c.aux_sym_4629 (aux_lem_1208 hk) (aux_eq_lem_4216 hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) aux_decl_38 α * π * aux_eq_lem_10626 hk * π * aux_decl_38 α⁻¹ + aux_decl_38 α * aux_sym_5336 * aux_decl_38 α⁻¹ - aux_decl_38 α * aux_sym_3657 - aux_sym_5555 * aux_decl_38 α⁻¹ - π * aux_eq_lem_4216 hk + aux_sym_5336)
    change aux_decl_38 α * π = π * aux_decl_38 α
    linear_combination (norm := noncomm_ring) this * aux_decl_38 α - aux_decl_38 α * π * aux_eq_lem_10626 hk
  · obtain ⟨g₂, aux_sym_1112, rfl⟩ := e.fld_1150.aux_sym_9570 _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem aux_sym_1112 g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.aux_sym_92 hk t.2.1
    have aux_sym_2926 : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; aux_sym_5312.aux_decl_262 a ν ▸ s.aux_sym_2926 dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin aux_sym_5312 s.d.un aux_sym_1464 mu aux_sym_2926
    exact ⟨s.aux_sym_90 dg t (M.aux_lem_5686 ▸ m) z, _, t', t1, aux_sym_2926, t2⟩
  · obtain ⟨h_step_20693, rfl, z, y, co, z'⟩ := q.lift aux_sym_5312 ν
    have m := (s.d.aux_sym_1814 _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.aux_sym_9828.aux_sym_7026 _ (M.aux_lem_5686 ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.aux_sym_9299 x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← complex_eq_lem_416, s.d.aux_decl_389.aux_decl_130 s.d.r _ _, s.d.aux_sym_326, aux_sym_422 (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.aux_sym_92 hk t.2.1
    obtain rfl : ν = h_step_20693 := aux_eq_lem_12124 s.d.σ fun j => (s.val dg t m (by rw [s.d.aux_sym_326, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin aux_sym_5312 s.d.un aux_sym_1464 mu aux_sym_2926
    refine ⟨τ, t', t1, ⟨_, t, s.aux_decl_212 dg hk fun j => ?_, M.aux_lem_5686 ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (aux_sym_4323 e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => aux_sym_5312.aux_decl_262 a ν ▸ aux_sym_2926 i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.aux_sym_9299 x, ← complex_eq_lem_416, ← s.d.aux_decl_389, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.aux_sym_9299, (f.ker x).2 a]), neg_zero, mulVec_zero]

end aux_sym_6671.aux_sym_6390.aux_sym_8820
