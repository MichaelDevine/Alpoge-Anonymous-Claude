import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMemPart5
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart16

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {h j m n r t : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν : ℂ} {R : Subring ℂ}
    {z : MatrixStruct42 (Fin h)}
  {v w : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin h)} {A : ValuationSubring ℂ}

theorem CoreArithmeticNs18.core_arithmetic_mem_lem_34 {ι : Type} {x : ι → ℂ} {ν' : ℂ} (p : CoreArithmeticNs18 R x ν) (q : ∀ i,
    x i / ν' ∈ R) :
    ν / ν' ∈ R :=
  have ⟨_, _, i, i₀, k⟩ := p
  div_mul_div_cancel₀ i₀ ▸ R.mul_mem k (q i)

variable (W v w n) in
structure CoreArithmeticNs4 : Prop where
  left : CoreArithmeticNs1914 W v
  right : CoreArithmeticNs1914 W w
  adjoint : ∀ a c, wittSubspaceDef_82 (w a) c = wittSubspaceDef_82 a (v c)
  square : ∀ a, v (w (v a)) = n • v a

namespace CoreArithmeticNs4

theorem symm (p : CoreArithmeticNs4 n W v w) : CoreArithmeticNs4 n W w v := by
  have adj (a c) : wittSubspaceDef_82 (v a) c = wittSubspaceDef_82 a (w c) := by
    rw [core_arithmetic_eq_zero_lem_1002, ← p.adjoint, ← core_arithmetic_eq_zero_lem_1002]
  refine ⟨p.right, p.left, adj, fun a => core_arithmetic_eq_lem_22420 fun c => ?_⟩
  rw [p.adjoint, adj, p.adjoint, p.square, matrix_linear_eq_lem_13300, matrix_linear_eq_lem_7806,
    p.adjoint]

theorem core_arithmetic_eq_lem_18764 (p : CoreArithmeticNs4 n W v w) (m : ℕ) (a c) :
    wittSubspaceDef_82 ((n + m) • a - 2 • w (v a)) ((n + m) • c - 2 • w (v c)) + 4 * m * wittSubspaceDef_82
      (v a) (v c) = (n + m) ^ 2 * wittSubspaceDef_82 a c := by
  have sub (a b c : MatrixStruct42 (Fin h)) :
    wittSubspaceDef_82 (a - b) c = wittSubspaceDef_82 a c - wittSubspaceDef_82 b c ∧
    wittSubspaceDef_82 c (a - b) = wittSubspaceDef_82 c a - wittSubspaceDef_82 c b := by
    constructor <;> simp [wittSubspaceDef_82] <;> ring
  simp only [sub, matrix_linear_eq_lem_13300, matrix_linear_eq_lem_7806, p.adjoint, p.square,
    ← p.symm.adjoint a]
  push_cast
  ring

theorem core_arithmetic_mem_lem_34 [IsLocalRing R] (p : CoreArithmeticNs4 n W v w) (hW : ComplexAnalyticNs12 W)
    (b : CoreArithmeticNs76 r W κ R) (hr : 2 ≤ r) {B G}
    (hG : CoreArithmeticNs596 W R r t B G) {c : ℕ} (ht : Even (r * (n + m) + t + r)) (hc : (n + m) ^ 2 + c =
      (r ^ j) ^ 2)
    (hB : ∀ a a', B a a' = 4 * m * wittSubspaceDef_82 (v a) (v a') + c * wittSubspaceDef_82 a a')
    (hz : CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) z) ν) (l) :
    coreArithmeticDef_1590 W κ (r ^ 2) ((n + m) • z - 2 • w (v z)) l * G z / ν ^ (r ^ j) ^ 2 ∈ R :=
  (((p.right.comp p.left).core_arithmetic_eq_lem_19454 hW b (by omega) (n + m) l).mul hG).core_arithmetic_mem_lem_34 hW b hr ht
    (fun a a' => by
    rw [Pi.add_apply, Pi.add_apply, hB, ← add_assoc, ← hc]
    exact (congrArg (· + _) (p.core_arithmetic_eq_lem_18764 m a a')).trans (by push_cast; ring)) hz

end CoreArithmeticNs4

theorem core_arithmetic_eq_lem_14084 {c : ℕ} (e : n ^ 2 + c = (r ^ j) ^ 2) : Even (r * n + c * (r * 1) + r) := by
  rw [show r * n + c * (r * 1) + r = r * (n + c + 1) by ring, Nat.even_mul, or_iff_not_imp_left,
    Nat.not_even_iff_odd, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add,
      ← Nat.odd_pow_iff two_ne_zero (n := n),
    ← Nat.odd_add, e]
  exact fun o => o.pow.pow

theorem core_arithmetic_eq_of_cont_lem_2 (A : ValuationSubring ℂ) : ∃ f : ℂ → Additive A.ValueGroupˣ,
    (∀ x ≠ 0, ∀ y ≠ 0, f (x * y) = f x + f y ∧ (f x ≤ f y ↔ x / y ∈ A)) ∧ ∀ x ≠ 0, ∀ k : ℕ,
      f (x ^ k) = k • f x := by
  classical
  refine ⟨fun x =>
    if o : x = 0 then 0 else .ofMul (.mk0 (A.valuation x) (A.valuation.ne_zero_iff.2 o)),
    fun x x₀ y y₀ => ⟨?_, ?_⟩, fun x x₀ k => ?_⟩
  · simp only [x₀, y₀, mul_ne_zero x₀ y₀, dite_false]
    exact Units.ext (map_mul _ _ _)
  · simp only [x₀, y₀, dite_false]
    rw [← A.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 (A.valuation.ne_zero_iff.2 y₀))]
    rfl
  · simp only [x₀, pow_ne_zero k x₀, dite_false]
    exact Units.ext (map_pow _ _ _)

variable (b : CoreArithmeticNs76 r W κ A.toSubring) (hW : ComplexAnalyticNs12 W) (hr : 2 ≤ r)
include b hW hr

theorem CoreArithmeticNs76.core_arithmetic_exists_lem_110 (z) :
    ∃ l, CoreArithmeticNs18 A.toSubring (coreArithmeticDef_1590 W κ (r ^ 2) z) (coreArithmeticDef_1590 W κ
      (r ^ 2) z l) := by
  have r₀ := NeZero.mk (show r ^ 2 ≠ 0 by positivity)
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : CoreArithmeticStruct10 (Fin h) (r ^ 2) =>
    A.valuation (coreArithmeticDef_1590 W κ (r ^ 2) z (coreArithmeticDef_2590 c))
  choose u hu d hd using b.core_arithmetic_eq_lem_278 hW r₀.out
  have c₀ : coreArithmeticDef_1590 W κ (r ^ 2) z (coreArithmeticDef_2590 c) ≠ 0 :=
    fun o => (b.polynomial_rings_exists_lem_4 hW hr z).elim fun l ne =>
    right_ne_zero_of_mul ((hd l z).symm.trans_ne ne) (by simpa [o] using hc (d l))
  refine ⟨coreArithmeticDef_2590 c, c₀, fun l => ?_, coreArithmeticDef_2590 c, c₀, (div_self c₀).symm ▸ one_mem _⟩
  rw [hd, mul_div_assoc]
  refine mul_mem (hu l) ((A.valuation_le_one_iff _).1 ?_)
  rw [map_div₀]
  exact div_le_one_of_le₀ (hc _) zero_le

theorem CoreArithmeticNs4.core_arithmetic_exists_lem_26 (p : CoreArithmeticNs4 n W v w) (n₀ : n ≠ 0) (m₀ : m ≠ 0)
    (hm : n + m = r ^ j)
    (fix : v z = z) (hz : CoreArithmeticNs18 A.toSubring (coreArithmeticDef_1590 W κ (r ^ 2) z) ν) :
    ∃ l, coreArithmeticDef_1590 W κ (r ^ 2) ((n + m) • z - 2 • w z) l ≠ 0 ∧
      ν ^ (r ^ j) ^ 2 / (coreArithmeticDef_1590 W κ (r ^ 2) ((n + m) • z - 2 • w z) l * ν ^ (4 * m)) ∈
        A := by
  have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
  have r₀ : r ≠ 0 := by omega
  choose l hl using b.core_arithmetic_exists_lem_110 hW hr
  obtain ⟨matrixLinearDef_900, two, pow⟩ := core_arithmetic_eq_of_cont_lem_2 A
  obtain ⟨f, hf⟩ :
    ∃ f : MatrixStruct42 (Fin h) → _, ∀ {z ν}, CoreArithmeticNs18 A.toSubring (coreArithmeticDef_1590 W κ (r ^ 2) z) ν →
      matrixLinearDef_900 ν = f z :=
        ⟨_, fun {z ν} k => le_antisymm ((two _ k.1 _ (hl z).1).2.2 (k.core_arithmetic_mem_lem_34 (hl z).2.1))
        ((two _ (hl z).1 _ k.1).2.2 (k.2.1 _))⟩
  have le {x y z ξ η ν} (a : CoreArithmeticNs18 A.toSubring (coreArithmeticDef_1590 W κ (r ^ 2) x) ξ)
      (b : CoreArithmeticNs18 A.toSubring (coreArithmeticDef_1590 W κ (r ^ 2) y) η)
      (c : CoreArithmeticNs18 A.toSubring (coreArithmeticDef_1590 W κ (r ^ 2) z) ν) (i k : ℕ) :
      (ξ * η ^ i / ν ^ k ∈ A ↔ f x + i • f y ≤ k • f z) ∧ (ν ^ k / (ξ * η ^ i) ∈ A ↔
        k • f z ≤ f x + i • f y) := by
    rw [← hf a, ← hf b, ← hf c, ← pow _ b.1, ← pow _ c.1, ← (two _ a.1 _ (pow_ne_zero i b.1)).1]
    exact ⟨(two _ (mul_ne_zero a.1 (pow_ne_zero i b.1)) _ (pow_ne_zero k c.1)).2.symm,
      (two _ (pow_ne_zero k c.1) _ (mul_ne_zero a.1 (pow_ne_zero i b.1))).2.symm⟩
  have law (x y) : f (x + y) + f (x - y) = 2 • f x + 2 • f y := by
    obtain ⟨ξ, η, p, q, e⟩ := b.core_arithmetic_exists_lem_98 hW hr (hl x) (hl y)
    rw [← hf p, ← hf q, ← (two _ p.1 _ q.1).1, e,
      (two _ (pow_ne_zero 2 (hl x).1) _ (pow_ne_zero 2 (hl y).1)).1,
      pow _ (hl x).1, pow _ (hl y).1, hf (hl x), hf (hl y)]
  have key {v w} (p : CoreArithmeticNs4 n W v w) (x) :
      n • f ((n + m) • x - 2 • w (v x)) + (4 * m) • f (w (v x)) = (n * (n + m) ^ 2) • f x := by
    refine core_arithmetic_eq_lem_844 law (β := (w ∘ₗ v).toAddMonoidHom) n₀ (fun x =>
      p.symm.square _) (fun x => ?_) rfl x
    obtain ⟨c, hc⟩ :=
      Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (Nat.lt_pow_self hr (n := n)).le 2)
    have := p.core_arithmetic_mem_lem_34 (m := 0) hW b hr ((core_arithmetic_eq_lem_4966.core_arithmetic_eq_lem_19454 hW b r₀ 1 (l x)).pow c)
      (core_arithmetic_eq_lem_14084 hc.symm) hc.symm (by simp) (hl x) (l (n • x - 2 • w (v x)))
    simp only [Pi.pow_apply, LinearMap.zero_apply, smul_zero, sub_zero, one_smul] at this
    exact le_of_add_le_add_right (((le (hl _) (hl x) (hl x) _ _).1.1 this).trans_eq (by
      rw [hc, add_nsmul]))
  have sq : (n + m) ^ 2 + 0 = (r ^ j) ^ 2 := by rw [hm, add_zero]
  have low := p.symm.core_arithmetic_mem_lem_34 hW b hr ((p.right.core_arithmetic_eq_lem_19130 hW b r₀ (l (w z))).pow (2 * m))
    (by simpa using core_arithmetic_eq_lem_14084 sq) sq (fun a a' => by
      simp; ring) hz (l ((n + m) • z - 2 • v (w z)))
  rw [Pi.pow_apply, ← pow_mul, ← mul_assoc, ← hm] at low
  replace low := nsmul_le_nsmul_right ((le (hl _) (hl (w z)) hz _ _).1.1 low) n
  have scale : f (v (w z)) = n • n • f z := by
    have zero : f 0 = 0 := by simpa using core_arithmetic_eq_lem_24308 law 0 0 z z
    simpa [show v (w z) = n • z by
      simpa only [fix] using p.square z, sq, ← mul_nsmul', ← natCast_zsmul, pow_two,
      mul_zsmul] using core_arithmetic_eq_lem_24308 law n 0 z z
  rw [← mul_nsmul', ← key p.symm z, nsmul_add, add_le_add_iff_left, scale, smul_comm] at low
  replace low := le_of_nsmul_le_nsmul_right n₀ (le_of_nsmul_le_nsmul_right (n := 4 * m) (by
    omega) low)
  refine ⟨l _, (hl _).1, (le (hl _) hz hz _ _).2.2 (le_of_nsmul_le_nsmul_right n₀ ?_)⟩
  rw [← hm, ← mul_nsmul', ← key p z, fix, nsmul_add, smul_comm n (4 * m)]
  exact add_le_add_right (nsmul_le_nsmul_right low _) _

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g h k n q r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν μ : ℂ} {R₀ R : Subring ℂ}
    {Γ : Subgroup (RingAut ℂ)}
  {X : PolynomialRingsNs1366 g k Γ} {N Q' : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin h)}
    {Q : MatrixStruct42 (Fin h) →ₗ[ℝ] MatrixStruct42 (Fin g)} {a : MatrixStruct42 (Fin g)}

theorem CoreArithmeticNs18.mono {ι : Type} {x : ι → ℂ} (p : CoreArithmeticNs18 R₀ x ν) (le : R₀ ≤ R) :
    CoreArithmeticNs18 R x ν :=
  ⟨p.1, fun i => le (p.2.1 i), p.2.2.imp fun _ k => ⟨k.1, le k.2⟩⟩

theorem PolynomialRingsNs1366.CoreArithmeticNs1690.core_arithmetic_mem_lem_34 [IsLocalRing R] (e : X.CoreArithmeticNs1690 W N Q' Q q n)
    (b : CoreArithmeticNs76 r W κ R)
    (hr : 2 ≤ r) {d : ℕ} {F : MatrixStruct42 (Fin g) →
      ℂ} (hF : MatrixLinearNs1424 X.Ω X.lattice (r ^ 4 * q * (4 * d)) F)
    (int : X.IntegralAt r R F) (ha : CoreArithmeticNs18 R (coreArithmeticDef_1590 W κ (r ^ 2) (N (r ^ 2 • a))) ν) :
    F a / ν ^ (4 * d) ∈ R := by
  have r₀ : r ≠ 0 := by omega
  obtain ⟨A, le, dom⟩ := val_le_lem_100 R
  obtain ⟨left, w, right, adj, n, n₀, sq⟩ := e.tensor_liouville_exists_of_matrix_lem
  have p : CoreArithmeticNs4 n W (N ∘ₗ Q) w := ⟨left, right, adj, fun _ => sq _⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self hr (n := n + d))
  have hm : n + (d + (c + 1)) = r ^ (n + d) := by omega
  have fix : (N ∘ₗ Q) (N (r ^ 2 • a)) = N (r ^ 2 • a) := congrArg N (e.retract _)
  obtain ⟨l, l₀, inv⟩ := p.core_arithmetic_exists_lem_26 (b.mono le) e.absDef_314 hr n₀ (by omega) hm fix (ha.mono le)
  obtain ⟨h_step_hyp_23374, -, i, i₀, hi⟩ := id ha
  have sq : (n + (d + (c + 1))) ^ 2 + 0 = (r ^ (n + d)) ^ 2 := by rw [hm, add_zero]
  have form := left.core_arithmetic_eq_lem_19130 e.absDef_314 b r₀ i
  have one := p.core_arithmetic_mem_lem_34 e.absDef_314 b hr (form.pow (2 * (d + (c + 1)))) (by
    simpa using core_arithmetic_eq_lem_14084 sq) sq
    (fun _ _ => by simp; ring) ha l
  have two := p.core_arithmetic_mem_lem_34 e.absDef_314 b hr ((form.pow (2 * (c + 1))).mul (e.core_arithmetic_eq_lem_8854 r₀ hF int))
    (by simpa using core_arithmetic_eq_lem_14084 sq) sq (fun _ _ => by simp; ring) ha l
  simp only [Pi.mul_apply, Pi.pow_apply, fix, e.retract] at one two
  rw [← Nat.cast_smul_eq_nsmul ℝ (r ^ 2) a, inv_smul_smul₀ (by
    positivity), Nat.cast_smul_eq_nsmul] at two
  generalize coreArithmeticDef_1590 W κ (r ^ 2) (_ - _) l = y at l₀ inv one two
  generalize coreArithmeticDef_1590 W κ (r ^ 2) _ i = x at i₀ hi one two
  have s₀ := pow_ne_zero ((r ^ (n + d)) ^ 2) h_step_hyp_23374
  generalize ν ^ (r ^ (n + d)) ^ 2 = s at s₀ inv one two
  have unit := dom (y * ν ^ (4 * (d + (c + 1))) / s) (by
    convert R.mul_mem one (R.pow_mem hi (4 * (d + (c + 1)))) using 1
    rw [div_pow]
    field_simp
    ring) (inv_div _ s ▸ inv)
  convert R.mul_mem (R.mul_mem two (R.pow_mem hi (4 * (c + 1)))) unit using 1
  rw [div_pow]
  field_simp
  ring

theorem core_arithmetic_exists_lem_88 (hr : 2 ≤ r) : IsMatrixExistsPred108 r := by
  intro g h k Γ X W N Q' Q q n κ R₀ R _ m ψ e b le basis
  obtain ⟨d, hd⟩ : ∃ d, 4 * (64 * q) = d + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by have := e.ne_zero; omega)).symm⟩
  have deg : (16 * r ^ 2 * q) ^ 2 = r ^ 4 * q * (4 * (64 * q)) := by ring
  rw [deg] at basis ⊢
  let y (a) := coreArithmeticDef_1590 W κ (r ^ 2) (N (r ^ 2 • a))
  have span (l l') : ∃ c : Fin m → ℂ, (∀ i, c i ∈ R) ∧ ∀ a ν, y a l * y a l' ^ d / ν = ∑ i,
    c i * (ψ i a / ν) := by
    obtain ⟨form, int⟩ := e.matrix_linear_eq_lem_3130 b (by omega) l l' (d := d) ⟨128 * q - 1, by omega⟩ rfl
    obtain ⟨c, hc, mem⟩ := basis.matrix_linear_eq_zero_of_matrix_sum_lem _ (hd ▸ form)
    refine ⟨c, fun i => le (mem int i), fun a ν => (congrArg (· / ν) (congrFun hc a)).trans ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have bound {S : Subring ℂ} [IsLocalRing S] (le : R₀ ≤ S) {a ν} (p : CoreArithmeticNs18 S (y a) ν) (i) :
      ψ i a / ν ^ (d + 1) ∈ S :=
        hd ▸ e.core_arithmetic_mem_lem_34 (b.mono le) hr (basis.form i) (fun j x o => le (basis.integral i j x o)) p
  have down {a μ} (p : CoreArithmeticNs18 R (ψ · a) μ) : ∃ ν, CoreArithmeticNs18 R (y a) ν ∧ ν ^ (d + 1) / μ ∈ R := by
    obtain ⟨A, le', dom⟩ := val_le_lem_100 R
    have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
    obtain ⟨l, hl⟩ := (b.mono (le.trans le')).core_arithmetic_exists_lem_110 e.absDef_314 hr (N (r ^ 2 • a))
    have mem (l') : y a l' * y a l ^ d / μ ∈ R := (span l' l).elim fun c k =>
      k.2 a μ ▸ sum_mem fun i _ => mul_mem (k.1 i) (p.2.1 i)
    have top : y a l ^ (d + 1) / μ ∈ R := pow_succ' (y a l) d ▸ mem l
    have l₀ : y a l ≠ 0 := hl.1
    refine ⟨_, ⟨l₀, fun l' => ?_, l, l₀, (div_self l₀).symm ▸ one_mem _⟩, top⟩
    convert R.mul_mem (mem l') (dom _ top (inv_div _ μ ▸ (p.mono le').core_arithmetic_mem_lem_34
      (bound (le.trans le') hl))) using 1
    have := p.1
    field_simp
    ring
  intro a μ p
  obtain ⟨ν, hν, top⟩ := down p
  refine ⟨fun a' μ' p' => ?_, fun s F hF int => ?_⟩
  · obtain ⟨ν', hν', -⟩ := down p'
    obtain ⟨-, ξ, -, k, -⟩ := (b.mono le).core_arithmetic_exists_lem_98 e.absDef_314 hr hν hν'
    rw [← map_sub, ← smul_sub] at k
    obtain ⟨h_poly_hyp_58, -, l, l₀, hl⟩ := id k
    obtain ⟨c, hc, sum⟩ := span l l
    obtain ⟨i, i₀, hi⟩ := core_arithmetic_exists_lem_26 hc (bound le k)
      (sum _ _ ▸ div_ne_zero (mul_ne_zero l₀ (pow_ne_zero _ l₀)) (pow_ne_zero _ h_poly_hyp_58))
      (by rw [← sum, ← pow_succ', inv_div, ← div_pow]; exact pow_mem hl _)
    exact ⟨_, pow_ne_zero _ h_poly_hyp_58, bound le k, i, (div_ne_zero_iff.1 i₀).1,
      inv_div _ (ξ ^ (d + 1)) ▸ hi⟩
  · convert R.mul_mem (e.core_arithmetic_mem_lem_34 (b.mono le) hr (d := 64 * q * s) (by convert hF using 1; ring)
      (fun j x o => le (int j x o)) hν) (R.pow_mem top s) using 1
    rw [div_pow, ← pow_mul, ← hd, mul_assoc 4, div_mul_div_cancel₀ (pow_ne_zero _ hν.1)]

end CoreArithmeticNs2522

end
