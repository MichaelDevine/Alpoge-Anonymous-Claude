module
public import Proofs.Measure.MeasurePolyFilterLe5
public import Proofs.Measure.MeasurePolyRingHom2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1091

section AuxNs1889
variable {k : Type} [Field k] [DecidableEq k]

theorem eq_of_poly_finset_lem_4 (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < aux_sym_2569 (fun _ => a) N f g) (s : OnePoint k) : γ • polyCoeffEvalDef_11 f g (γ • s) = polyCoeffEvalDef_11 f g s := by
  obtain ⟨hB, aux_sym_9892, aux_sym_7015⟩ := of_poly_finset_lem γ (fun _ => a) N id (γ • ·) h
  obtain ⟨hF, aux_sym_10862, aux_sym_7955⟩ := of_poly_finset_lem_6 γ (fun _ => a) N id (γ • ·) hB
  have back : auxDef_1133 (fun _ => a) N (fun v => γ • id v) (γ • ·) f g = aux_sym_2569 (fun _ => a) N f g := by
    unfold aux_sym_2569 auxDef_1133
    congr 1
    exact Finset.sum_nbij' (γ • ·) (γ • ·) hN hN hγ hγ fun _ _ => rfl
  have key : ∀ {F G : k[X]}, auxDef_1133 (fun _ => a) N id (fun v => γ • γ • v) F G = aux_sym_2569 (fun _ => a) N F G :=
    fun {F G} => by
      unfold aux_sym_2569 auxDef_1133
      congr 1
      exact Finset.sum_congr rfl fun v aux_sym_6589 => by simp only [id, hγ v aux_sym_6589]
  have pos := hpos
  rw [← back, ← aux_sym_9892, ← aux_sym_10862, key] at pos
  rw [congrFun (eq_of_poly_lem_170 h hF (eq_of_poly_finset_lem_2 (fun _ => ha) h hF hpos pos)) s, aux_sym_7955, aux_sym_7015]

def aux_decl_341 (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of]
    intro h
    exact h2 (mul_self_eq_zero.1 (by linear_combination -h)))

omit [DecidableEq k] in
private theorem matrix_eq_lem_280 (h2 : (2 : k) ≠ 0) : (aux_decl_341 h2 : Matrix (Fin 2) (Fin 2) k) = !![4, -12; 1, -4] :=
  rfl

theorem aux_eq_lem_10907 (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    aux_decl_341 h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
  simp [OnePoint.smul_some_eq_ite, matrix_eq_lem_280, hs']
  rw [div_eq_iff hs']
  linear_combination e

theorem aux_eq_lem_7779 (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : aux_decl_341 h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty => simp [matrix_eq_lem_280, OnePoint.smul_infty_eq_ite] at hs
  | coe x =>
    have hx : x + -4 ≠ 0 := fun hx => by simp [matrix_eq_lem_280, OnePoint.smul_some_eq_ite, hx] at hs
    simp [matrix_eq_lem_280, OnePoint.smul_some_eq_ite, hx] at hs
    have e := (div_eq_iff hx).1 hs
    have : (x - 6) * (x - 2) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by rw [sub_eq_zero.1 h])
    · exact .inr (by rw [sub_eq_zero.1 h])

theorem aux_sym_10503 (h2 : (2 : k) ≠ 0) : aux_decl_341 h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  aux_eq_lem_10907 h2 (fun h => h2 (mul_self_eq_zero.1 (by linear_combination -h))) (by ring)

theorem aux_sym_8309 (h2 : (2 : k) ≠ 0) : aux_decl_341 h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  aux_eq_lem_10907 h2 (fun h => h2 (by linear_combination -2 * h)) (by ring)

theorem aux_sym_4314 (h2 : (2 : k) ≠ 0) : aux_decl_341 h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  aux_eq_lem_10907 h2 (fun h => h2 (by linear_combination -h)) (by ring)

theorem aux_eq_lem_816 (h2 : (2 : k) ≠ 0) : aux_decl_341 h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  aux_eq_lem_10907 h2 (fun h => h2 (by linear_combination h)) (by ring)
end AuxNs1889

variable {p : ℕ} [Fact p.Prime]

theorem aux_sym_4152 {v : OnePoint (ZMod p)} :
    v ∈ aux_sym_1150 p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  show v ∈ ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩ ↔ _
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩

theorem zmod_ne_zero_lem_28 (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
  omega

theorem zmod_eq_lem_202 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < aux_sym_2569 (fun _ => a) (aux_sym_1150 p) f g) :
    polyCoeffEvalDef_11 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      polyCoeffEvalDef_11 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := zmod_ne_zero_lem_28 hp
  have hN : ∀ v ∈ aux_sym_1150 p, aux_decl_341 h2 • v ∈ aux_sym_1150 p ∧ aux_decl_341 h2 • aux_decl_341 h2 • v = v := fun v aux_sym_6589 => by
    rcases aux_sym_4152.1 aux_sym_6589 with rfl | rfl | rfl <;>
      simp [aux_sym_4152, aux_sym_10503, aux_sym_4314, aux_sym_8309]
  refine aux_eq_lem_7779 h2 ?_
  have := eq_of_poly_finset_lem_4 (aux_decl_341 h2) (fun v aux_sym_6589 => (hN v aux_sym_6589).1) (fun v aux_sym_6589 => (hN v aux_sym_6589).2) ha h hpos (6 : ZMod p)
  rwa [aux_eq_lem_816] at this

end aux_sym_4249.aux_sym_1256.AuxNs1091
