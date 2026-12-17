import Proofs.Matrix.MatrixLinearMapLocalRingMem4
import Proofs.Submodule.TraceSubmoduleLinearMapEq

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {h j m n r t : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν : ℂ} {R : Subring ℂ}
    {z : auxDef_5114 (Fin h)}
  {v w : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin h)} {A : ValuationSubring ℂ}

theorem AuxNs48.aux_lem_535 {ι : Type} {x : ι → ℂ} {ν' : ℂ} (p : AuxNs48 R x ν) (q : ∀ i,
    x i / ν' ∈ R) :
    ν / ν' ∈ R :=
  have ⟨_, _, i, i₀, k⟩ := p
  div_mul_div_cancel₀ i₀ ▸ R.mul_mem k (q i)

variable (W v w n) in
structure AuxNs16 : Prop where
  left : AuxNs3271 W v
  right : AuxNs3271 W w
  adjoint : ∀ a c, auxDef_850 (w a) c = auxDef_850 a (v c)
  square : ∀ a, v (w (v a)) = n • v a

namespace AuxNs16

theorem symm (p : AuxNs16 n W v w) : AuxNs16 n W w v := by
  have adj (a c) : auxDef_850 (v a) c = auxDef_850 a (w c) := by
    rw [aux_eq_lem_15463, ← p.adjoint, ← aux_eq_lem_15463]
  refine ⟨p.right, p.left, adj, fun a => aux_eq_lem_14466 fun c => ?_⟩
  rw [p.adjoint, adj, p.adjoint, p.square, aux_eq_lem_15744, aux_eq_lem_9137,
    p.adjoint]

theorem aux_eq_lem_12117 (p : AuxNs16 n W v w) (m : ℕ) (a c) :
    auxDef_850 ((n + m) • a - 2 • w (v a)) ((n + m) • c - 2 • w (v c)) + 4 * m * auxDef_850
      (v a) (v c) = (n + m) ^ 2 * auxDef_850 a c := by
  have sub (a b c : auxDef_5114 (Fin h)) :
    auxDef_850 (a - b) c = auxDef_850 a c - auxDef_850 b c ∧
    auxDef_850 c (a - b) = auxDef_850 c a - auxDef_850 c b := by
    constructor <;> simp [auxDef_850] <;> ring
  simp only [sub, aux_eq_lem_15744, aux_eq_lem_9137, p.adjoint, p.square,
    ← p.symm.adjoint a]
  push_cast
  ring

theorem aux_lem_535 [IsLocalRing R] (p : AuxNs16 n W v w) (hW : AuxNs628 W)
    (b : AuxNs154 r W κ R) (hr : 2 ≤ r) {B G}
    (hG : AuxNs1135 W R r t B G) {c : ℕ} (ht : Even (r * (n + m) + t + r)) (hc : (n + m) ^ 2 + c =
      (r ^ j) ^ 2)
    (hB : ∀ a a', B a a' = 4 * m * auxDef_850 (v a) (v a') + c * auxDef_850 a a')
    (hz : AuxNs48 R (complexDef_335 W κ (r ^ 2) z) ν) (l) :
    complexDef_335 W κ (r ^ 2) ((n + m) • z - 2 • w (v z)) l * G z / ν ^ (r ^ j) ^ 2 ∈ R :=
  (((p.right.comp p.left).aux_lem_25265 hW b (by omega) (n + m) l).mul hG).aux_lem_535 hW b hr ht
    (fun a a' => by
    rw [Pi.add_apply, Pi.add_apply, hB, ← add_assoc, ← hc]
    exact (congrArg (· + _) (p.aux_eq_lem_12117 m a a')).trans (by push_cast; ring)) hz

end AuxNs16

theorem aux_lem_18238 {c : ℕ} (e : n ^ 2 + c = (r ^ j) ^ 2) : Even (r * n + c * (r * 1) + r) := by
  rw [show r * n + c * (r * 1) + r = r * (n + c + 1) by ring, Nat.even_mul, or_iff_not_imp_left,
    Nat.not_even_iff_odd, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add,
      ← Nat.odd_pow_iff two_ne_zero (n := n),
    ← Nat.odd_add, e]
  exact fun o => o.pow.pow

theorem of_complex_lem_189 (A : ValuationSubring ℂ) : ∃ f : ℂ → Additive A.ValueGroupˣ,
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

variable (b : AuxNs154 r W κ A.toSubring) (hW : AuxNs628 W) (hr : 2 ≤ r)
include b hW hr

theorem AuxNs154.aux_lem_2460 (z) :
    ∃ l, AuxNs48 A.toSubring (complexDef_335 W κ (r ^ 2) z) (complexDef_335 W κ
      (r ^ 2) z l) := by
  have r₀ := NeZero.mk (show r ^ 2 ≠ 0 by positivity)
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : auxDef_246 (Fin h) (r ^ 2) =>
    A.valuation (complexDef_335 W κ (r ^ 2) z (auxDef_12637 c))
  choose u hu d hd using b.aux_lem_569 hW r₀.out
  have c₀ : complexDef_335 W κ (r ^ 2) z (auxDef_12637 c) ≠ 0 :=
    fun o => (b.aux_ne_zero_lem_11 hW hr z).elim fun l ne =>
    right_ne_zero_of_mul ((hd l z).symm.trans_ne ne) (by simpa [o] using hc (d l))
  refine ⟨auxDef_12637 c, c₀, fun l => ?_, auxDef_12637 c, c₀, (div_self c₀).symm ▸ one_mem _⟩
  rw [hd, mul_div_assoc]
  refine mul_mem (hu l) ((A.valuation_le_one_iff _).1 ?_)
  rw [map_div₀]
  exact div_le_one_of_le₀ (hc _) zero_le

theorem AuxNs16.aux_ne_zero_lem_20 (p : AuxNs16 n W v w) (n₀ : n ≠ 0) (m₀ : m ≠ 0)
    (hm : n + m = r ^ j)
    (fix : v z = z) (hz : AuxNs48 A.toSubring (complexDef_335 W κ (r ^ 2) z) ν) :
    ∃ l, complexDef_335 W κ (r ^ 2) ((n + m) • z - 2 • w z) l ≠ 0 ∧
      ν ^ (r ^ j) ^ 2 / (complexDef_335 W κ (r ^ 2) ((n + m) • z - 2 • w z) l * ν ^ (4 * m)) ∈
        A := by
  have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
  have r₀ : r ≠ 0 := by omega
  choose l hl using b.aux_lem_2460 hW hr
  obtain ⟨aux_sym_6360, two, pow⟩ := of_complex_lem_189 A
  obtain ⟨f, hf⟩ :
    ∃ f : auxDef_5114 (Fin h) → _, ∀ {z ν}, AuxNs48 A.toSubring (complexDef_335 W κ (r ^ 2) z) ν →
      aux_sym_6360 ν = f z :=
        ⟨_, fun {z ν} k => le_antisymm ((two _ k.1 _ (hl z).1).2.2 (k.aux_lem_535 (hl z).2.1))
        ((two _ (hl z).1 _ k.1).2.2 (k.2.1 _))⟩
  have le {x y z ξ η ν} (a : AuxNs48 A.toSubring (complexDef_335 W κ (r ^ 2) x) ξ)
      (b : AuxNs48 A.toSubring (complexDef_335 W κ (r ^ 2) y) η)
      (c : AuxNs48 A.toSubring (complexDef_335 W κ (r ^ 2) z) ν) (i k : ℕ) :
      (ξ * η ^ i / ν ^ k ∈ A ↔ f x + i • f y ≤ k • f z) ∧ (ν ^ k / (ξ * η ^ i) ∈ A ↔
        k • f z ≤ f x + i • f y) := by
    rw [← hf a, ← hf b, ← hf c, ← pow _ b.1, ← pow _ c.1, ← (two _ a.1 _ (pow_ne_zero i b.1)).1]
    exact ⟨(two _ (mul_ne_zero a.1 (pow_ne_zero i b.1)) _ (pow_ne_zero k c.1)).2.symm,
      (two _ (pow_ne_zero k c.1) _ (mul_ne_zero a.1 (pow_ne_zero i b.1))).2.symm⟩
  have law (x y) : f (x + y) + f (x - y) = 2 • f x + 2 • f y := by
    obtain ⟨ξ, η, p, q, e⟩ := b.aux_eq_lem_1121 hW hr (hl x) (hl y)
    rw [← hf p, ← hf q, ← (two _ p.1 _ q.1).1, e,
      (two _ (pow_ne_zero 2 (hl x).1) _ (pow_ne_zero 2 (hl y).1)).1,
      pow _ (hl x).1, pow _ (hl y).1, hf (hl x), hf (hl y)]
  have key {v w} (p : AuxNs16 n W v w) (x) :
      n • f ((n + m) • x - 2 • w (v x)) + (4 * m) • f (w (v x)) = (n * (n + m) ^ 2) • f x := by
    refine aux_eq_lem_638 law (β := (w ∘ₗ v).toAddMonoidHom) n₀ (fun x =>
      p.symm.square _) (fun x => ?_) rfl x
    obtain ⟨c, hc⟩ :=
      Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (Nat.lt_pow_self hr (n := n)).le 2)
    have := p.aux_lem_535 (m := 0) hW b hr ((aux_lem_6433.aux_lem_25265 hW b r₀ 1 (l x)).pow c)
      (aux_lem_18238 hc.symm) hc.symm (by simp) (hl x) (l (n • x - 2 • w (v x)))
    simp only [Pi.pow_apply, LinearMap.zero_apply, smul_zero, sub_zero, one_smul] at this
    exact le_of_add_le_add_right (((le (hl _) (hl x) (hl x) _ _).1.1 this).trans_eq (by
      rw [hc, add_nsmul]))
  have sq : (n + m) ^ 2 + 0 = (r ^ j) ^ 2 := by rw [hm, add_zero]
  have low := p.symm.aux_lem_535 hW b hr ((p.right.aux_lem_24818 hW b r₀ (l (w z))).pow (2 * m))
    (by simpa using aux_lem_18238 sq) sq (fun a a' => by
      simp; ring) hz (l ((n + m) • z - 2 • v (w z)))
  rw [Pi.pow_apply, ← pow_mul, ← mul_assoc, ← hm] at low
  replace low := nsmul_le_nsmul_right ((le (hl _) (hl (w z)) hz _ _).1.1 low) n
  have scale : f (v (w z)) = n • n • f z := by
    have zero : f 0 = 0 := by simpa using aux_eq_lem_15651 law 0 0 z z
    simpa [show v (w z) = n • z by
      simpa only [fix] using p.square z, sq, ← mul_nsmul', ← natCast_zsmul, pow_two,
      mul_zsmul] using aux_eq_lem_15651 law n 0 z z
  rw [← mul_nsmul', ← key p.symm z, nsmul_add, add_le_add_iff_left, scale, smul_comm] at low
  replace low := le_of_nsmul_le_nsmul_right n₀ (le_of_nsmul_le_nsmul_right (n := 4 * m) (by
    omega) low)
  refine ⟨l _, (hl _).1, (le (hl _) hz hz _ _).2.2 (le_of_nsmul_le_nsmul_right n₀ ?_)⟩
  rw [← hm, ← mul_nsmul', ← key p z, fix, nsmul_add, smul_comm n (4 * m)]
  exact add_le_add_right (nsmul_le_nsmul_right low _) _

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g h k n q r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν μ : ℂ} {R₀ R : Subring ℂ}
    {Γ : Subgroup (RingAut ℂ)}
  {X : AuxNs3983 g k Γ} {N Q' : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin h)}
    {Q : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin g)} {a : auxDef_5114 (Fin g)}

theorem AuxNs48.mono {ι : Type} {x : ι → ℂ} (p : AuxNs48 R₀ x ν) (le : R₀ ≤ R) :
    AuxNs48 R x ν :=
  ⟨p.1, fun i => le (p.2.1 i), p.2.2.imp fun _ k => ⟨k.1, le k.2⟩⟩

theorem AuxNs3983.AuxNs2878.aux_lem_535 [IsLocalRing R] (e : X.AuxNs2878 W N Q' Q q n)
    (b : AuxNs154 r W κ R)
    (hr : 2 ≤ r) {d : ℕ} {F : auxDef_5114 (Fin g) →
      ℂ} (hF : AuxNs3529 X.Ω X.lattice (r ^ 4 * q * (4 * d)) F)
    (int : X.AuxNs5239 r R F) (ha : AuxNs48 R (complexDef_335 W κ (r ^ 2) (N (r ^ 2 • a))) ν) :
    F a / ν ^ (4 * d) ∈ R := by
  have r₀ : r ≠ 0 := by omega
  obtain ⟨A, le, dom⟩ := aux_lem_12667 R
  obtain ⟨left, w, right, adj, n, n₀, sq⟩ := e.aux_lem_29803
  have p : AuxNs16 n W (N ∘ₗ Q) w := ⟨left, right, adj, fun _ => sq _⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self hr (n := n + d))
  have hm : n + (d + (c + 1)) = r ^ (n + d) := by omega
  have fix : (N ∘ₗ Q) (N (r ^ 2 • a)) = N (r ^ 2 • a) := congrArg N (e.retract _)
  obtain ⟨l, l₀, inv⟩ := p.aux_ne_zero_lem_20 (b.mono le) e.aux_sym_5808 hr n₀ (by omega) hm fix (ha.mono le)
  obtain ⟨h_step_20693, -, i, i₀, hi⟩ := id ha
  have sq : (n + (d + (c + 1))) ^ 2 + 0 = (r ^ (n + d)) ^ 2 := by rw [hm, add_zero]
  have form := left.aux_lem_24818 e.aux_sym_5808 b r₀ i
  have one := p.aux_lem_535 e.aux_sym_5808 b hr (form.pow (2 * (d + (c + 1)))) (by
    simpa using aux_lem_18238 sq) sq
    (fun _ _ => by simp; ring) ha l
  have two := p.aux_lem_535 e.aux_sym_5808 b hr ((form.pow (2 * (c + 1))).mul (e.of_complex_lem_306 r₀ hF int))
    (by simpa using aux_lem_18238 sq) sq (fun _ _ => by simp; ring) ha l
  simp only [Pi.mul_apply, Pi.pow_apply, fix, e.retract] at one two
  rw [← Nat.cast_smul_eq_nsmul ℝ (r ^ 2) a, inv_smul_smul₀ (by
    positivity), Nat.cast_smul_eq_nsmul] at two
  generalize complexDef_335 W κ (r ^ 2) (_ - _) l = y at l₀ inv one two
  generalize complexDef_335 W κ (r ^ 2) _ i = x at i₀ hi one two
  have s₀ := pow_ne_zero ((r ^ (n + d)) ^ 2) h_step_20693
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

theorem aux_lem_2018 (hr : 2 ≤ r) : matrixLocalRingSubringDef r := by
  intro g h k Γ X W N Q' Q q n κ R₀ R _ m ψ e b le basis
  obtain ⟨d, hd⟩ : ∃ d, 4 * (64 * q) = d + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by have := e.ne_zero; omega)).symm⟩
  have deg : (16 * r ^ 2 * q) ^ 2 = r ^ 4 * q * (4 * (64 * q)) := by ring
  rw [deg] at basis ⊢
  let y (a) := complexDef_335 W κ (r ^ 2) (N (r ^ 2 • a))
  have span (l l') : ∃ c : Fin m → ℂ, (∀ i, c i ∈ R) ∧ ∀ a ν, y a l * y a l' ^ d / ν = ∑ i,
    c i * (ψ i a / ν) := by
    obtain ⟨form, int⟩ := e.aux_sym_2660 b (by omega) l l' (d := d) ⟨128 * q - 1, by omega⟩ rfl
    obtain ⟨c, hc, mem⟩ := basis.aux_sym_2770 _ (hd ▸ form)
    refine ⟨c, fun i => le (mem int i), fun a ν => (congrArg (· / ν) (congrFun hc a)).trans ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have bound {S : Subring ℂ} [IsLocalRing S] (le : R₀ ≤ S) {a ν} (p : AuxNs48 S (y a) ν) (i) :
      ψ i a / ν ^ (d + 1) ∈ S :=
        hd ▸ e.aux_lem_535 (b.mono le) hr (basis.form i) (fun j x o => le (basis.integral i j x o)) p
  have down {a μ} (p : AuxNs48 R (ψ · a) μ) : ∃ ν, AuxNs48 R (y a) ν ∧ ν ^ (d + 1) / μ ∈ R := by
    obtain ⟨A, le', dom⟩ := aux_lem_12667 R
    have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
    obtain ⟨l, hl⟩ := (b.mono (le.trans le')).aux_lem_2460 e.aux_sym_5808 hr (N (r ^ 2 • a))
    have mem (l') : y a l' * y a l ^ d / μ ∈ R := (span l' l).elim fun c k =>
      k.2 a μ ▸ sum_mem fun i _ => mul_mem (k.1 i) (p.2.1 i)
    have top : y a l ^ (d + 1) / μ ∈ R := pow_succ' (y a l) d ▸ mem l
    have l₀ : y a l ≠ 0 := hl.1
    refine ⟨_, ⟨l₀, fun l' => ?_, l, l₀, (div_self l₀).symm ▸ one_mem _⟩, top⟩
    convert R.mul_mem (mem l') (dom _ top (inv_div _ μ ▸ (p.mono le').aux_lem_535
      (bound (le.trans le') hl))) using 1
    have := p.1
    field_simp
    ring
  intro a μ p
  obtain ⟨ν, hν, top⟩ := down p
  refine ⟨fun a' μ' p' => ?_, fun s F hF int => ?_⟩
  · obtain ⟨ν', hν', -⟩ := down p'
    obtain ⟨-, ξ, -, k, -⟩ := (b.mono le).aux_eq_lem_1121 e.aux_sym_5808 hr hν hν'
    rw [← map_sub, ← smul_sub] at k
    obtain ⟨h_step_30717, -, l, l₀, hl⟩ := id k
    obtain ⟨c, hc, sum⟩ := span l l
    obtain ⟨i, i₀, hi⟩ := aux_ne_zero_lem_20 hc (bound le k)
      (sum _ _ ▸ div_ne_zero (mul_ne_zero l₀ (pow_ne_zero _ l₀)) (pow_ne_zero _ h_step_30717))
      (by rw [← sum, ← pow_succ', inv_div, ← div_pow]; exact pow_mem hl _)
    exact ⟨_, pow_ne_zero _ h_step_30717, bound le k, i, (div_ne_zero_iff.1 i₀).1,
      inv_div _ (ξ ^ (d + 1)) ▸ hi⟩
  · convert R.mul_mem (e.aux_lem_535 (b.mono le) hr (d := 64 * q * s) (by convert hF using 1; ring)
      (fun j x o => le (int j x o)) hν) (R.pow_mem top s) using 1
    rw [div_pow, ← pow_mul, ← hd, mul_assoc 4, div_mul_div_cancel₀ (pow_ne_zero _ hν.1)]

end AuxNs4304

end
