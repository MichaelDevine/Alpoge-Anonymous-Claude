import Proofs.MvPolynomial.MvpolyMatrixComplex74
import Proofs.Matrix.MatrixDetComplexEq28

set_option autoImplicit false
noncomputable section
namespace AuxNs893.C.AuxNs5340
open aux_sym_9078 Matrix Complex aux_sym_3620 aux_sym_3620.P
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103)
variable {g M : ℕ}

def Q (c : aux_sym_6119 g M) (b : ℕ) (F : complexDef_360 g → aux_sym_2711 g → ℂ) : Prop :=
  (∀ v ∈ aux_sym_6687 g, AuxNs790 (F v)) ∧ aux_sym_360 (aux_sym_10248 M) b fun v => aux_sym_3296 M c (F v) v / aux_sym_8380 M v
def aux_decl_364 (M : ℕ) (v : complexDef_360 g) (i : Option (Fin g)) (u : aux_sym_2711 g) : ℂ := i.elim 1 fun i => aux_sym_10534 M v i u
variable {c : aux_sym_6119 g M} {b b' : ℕ} {F F' : complexDef_360 g → aux_sym_2711 g → ℂ}
theorem Q.mono (h : Q c b F) (hb : b ≤ b' := by norm_num) : Q c b' F := ⟨h.1, h.2.mono hb⟩
theorem Q.congr (h : Q c b F) (e : ∀ v ∈ aux_sym_6687 g, ∀ u, F' v u = F v u) : Q c b F' :=
  ⟨fun v aux_sym_6589 => by rw [funext (e v aux_sym_6589)]; exact h.1 v aux_sym_6589, h.2.congr fun v aux_sym_6589 => by rw [funext (e v aux_sym_6589)]⟩
variable (aux_sym_7527 : convexComplexExpDef)
include aux_sym_7527
theorem Q.add (h : Q c b F) (h' : Q c b F') : Q c b fun v u => F v u + F' v u :=
  ⟨fun v aux_sym_6589 => aux_sym_5575 aux_sym_7527 (h.1 v aux_sym_6589) (h'.1 v aux_sym_6589), (h.2.add h'.2).congr fun v aux_sym_6589 => by
    rw [(aux_lem_10128 aux_sym_7527 M c).add' (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) (h.1 v aux_sym_6589) (h'.1 v aux_sym_6589), add_div]⟩
theorem Q.mul (h : Q c b F) (a : aux_sym_3759 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g) : Q c (b + 1) fun v u => aux_sym_10248 M a v * F v u :=
  ⟨fun v aux_sym_6589 => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) (h.1 v aux_sym_6589), (h.2.mul (aux_sym_360.aux_sym_353 a)).congr fun v aux_sym_6589 => by
    rw [(aux_lem_10128 aux_sym_7527 M c).aux_sym_828]; ring⟩
theorem Q.h (h : Q c b F) (i j : Fin g) : Q c (b + 1) fun v u => aux_sym_260 M v i j * F v u := h.mul aux_sym_7527 (.inr (.inr (i, j)))
theorem rep (aux_sym_4847 : auxDef_13114) (hM : aux_sym_5128 g M) (h : ∀ a, Q c b fun v u => aux_decl_364 M v a u * F v u) (i : Option (Fin g)) :
    Q c (b + 1) fun v u => aux_sym_6281 i u * F v u := by
  rcases i with _ | i
  · exact (h none).mono b.le_succ
  have e : ∀ v ∈ aux_sym_6687 g, (fun u => aux_sym_6281 (some i) u * F v u) = fun u => ∑ a, aux_sym_5487 M v a i * (aux_decl_364 M v (some a) u * F v u) :=
    fun v aux_sym_6589 => funext fun u => by
      have : u ᵥ* (aux_sym_5487 M v)⁻¹ ᵥ* aux_sym_5487 M v = u := by
        rw [vecMul_vecMul, nonsing_inv_mul _ ((aux_sym_4847 g M hM).2.2 v aux_sym_6589).2.1.isUnit, vecMul_one]
      simp only [← mul_assoc, ← Finset.sum_mul]
      have k : u i = ∑ a, aux_sym_10534 M v a u * aux_sym_5487 M v a i := (congrFun this i).symm
      have k' : u i = ∑ a, aux_sym_5487 M v a i * aux_sym_10534 M v a u := k.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
      exact congrArg (· * F v u) k'
  refine ⟨fun v aux_sym_6589 => ?_, (aux_sym_360.aux_sym_39 Finset.univ fun a => (h (some a)).2.mul (aux_sym_360.aux_sym_353 (.inr (.inl (a, i))))).congr fun v aux_sym_6589 => ?_⟩
  · beta_reduce
    rw [e v aux_sym_6589]
    exact sum_mem_of_complex_finset_lem_16 aux_sym_7527 _ fun a => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) ((h _).1 v aux_sym_6589)
  · beta_reduce
    rw [e v aux_sym_6589, (aux_lem_10128 aux_sym_7527 M c).aux_sym_39 aux_sym_7527 (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) _ _ fun a => (h (some a)).1 v aux_sym_6589, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by simp only [aux_sym_10248, Sum.elim_inr, Sum.elim_inl]; ring

theorem aux_decl_324 (aux_sym_7230 : aux_sym_8091) (hM : aux_sym_5128 g M) (i j k l : Option (Fin g)) :
    Q c 91 fun v u => aux_decl_364 M v i u * aux_decl_364 M v j u * aux_decl_364 M v k u * aux_decl_364 M v l u := by
  have r : ∀ {f : complexDef_360 g → ℂ}, aux_sym_360 (aux_sym_4184 M) 90 f → aux_sym_360 (aux_sym_10248 M) 90 f := aux_sym_360.rename .inl fun _ => rfl
  have q0 : Q c 1 fun _ _ => 1 := ⟨fun _ _ => complex_lem_246 aux_sym_7527, aux_sym_360.aux_sym_353 (φ := aux_sym_10248 M) (.inl (.inl c))⟩
  have aux_sym_1323 : ∀ i, Q c 1 fun v u => aux_sym_10534 M v i u := fun i =>
    ⟨fun v _ => aux_lem_2794 aux_sym_7527 M v i, aux_sym_360.aux_sym_353 (φ := aux_sym_10248 M) (.inl (.inr (.inl (c, i))))⟩
  have p2 : ∀ i j, Q c 90 fun v u => aux_sym_2416 M v i j u := fun i j =>
    ⟨fun v _ => aux_lem_10104 aux_sym_7527 v i j, r (aux_sym_7230 g M hM c i j i i).1⟩
  have aux_sym_838 : ∀ i j k, Q c 90 fun v u => aux_sym_9490 M v i j k u := fun i j k =>
    ⟨fun v _ => aux_lem_19817 aux_sym_7527 v i j k, r (aux_sym_7230 g M hM c i j k i).2.1⟩
  have aux_sym_2364 : ∀ i j k l, Q c 90 fun v u => aux_sym_4648 M v i j k l u := fun i j k l =>
    ⟨fun v _ => aux_lem_24273 aux_sym_7527 v i j k l, r (aux_sym_7230 g M hM c i j k l).2.2⟩
  have aux_sym_1492 : ∀ i j, Q c 90 fun v u => aux_sym_10534 M v i u * aux_sym_10534 M v j u := fun i j =>
    ((p2 i j).add aux_sym_7527 (q0.h aux_sym_7527 i j).mono).congr fun v _ u => by simp only [aux_sym_2416]; ring
  have aux_sym_4257 : ∀ i j k, Q c 90 fun v u => aux_sym_10534 M v i u * aux_sym_10534 M v j u * aux_sym_10534 M v k u := fun i j k =>
    ((aux_sym_838 i j k).add aux_sym_7527 ((((aux_sym_1323 k).h aux_sym_7527 i j).add aux_sym_7527 ((aux_sym_1323 j).h aux_sym_7527 i k)).add aux_sym_7527 ((aux_sym_1323 i).h aux_sym_7527 j k)).mono).congr
      fun v _ u => by simp only [aux_sym_9490]; ring
  have s : ∀ i j k l, Q c 91 fun v u => aux_sym_260 M v i j * aux_sym_2416 M v k l u + aux_sym_260 M v k l * aux_sym_2416 M v i j u +
      aux_sym_260 M v i j * (aux_sym_260 M v k l * 1) := fun i j k l =>
    (((p2 k l).h aux_sym_7527 i j).add aux_sym_7527 ((p2 i j).h aux_sym_7527 k l)).add aux_sym_7527 ((q0.h aux_sym_7527 k l).h aux_sym_7527 i j).mono
  have aux_sym_9620 : ∀ i j k l, Q c 91 fun v u => aux_sym_10534 M v i u * aux_sym_10534 M v j u * aux_sym_10534 M v k u * aux_sym_10534 M v l u := fun i j k l =>
    (((((aux_sym_2364 i j k l).mono (by norm_num)).add aux_sym_7527 (s i j k l)).add aux_sym_7527 (s i k j l)).add aux_sym_7527 (s i l j k)).congr
      fun v _ u => by simp only [aux_sym_4648, aux_sym_2416]; ring
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases l with _ | l <;>
    simp only [aux_decl_364, Option.elim, mul_one, one_mul]
  exacts [q0.mono, (aux_sym_1323 _).mono, (aux_sym_1323 _).mono, (aux_sym_1492 _ _).mono, (aux_sym_1323 _).mono, (aux_sym_1492 _ _).mono, (aux_sym_1492 _ _).mono, (aux_sym_4257 _ _ _).mono,
    (aux_sym_1323 _).mono, (aux_sym_1492 _ _).mono, (aux_sym_1492 _ _).mono, (aux_sym_4257 _ _ _).mono, (aux_sym_1492 _ _).mono, (aux_sym_4257 _ _ _).mono, (aux_sym_4257 _ _ _).mono, aux_sym_9620 _ _ _ _]

theorem aux_sym_4851 (aux_sym_4847 : auxDef_13114) (aux_sym_7230 : aux_sym_8091) : AuxNs5340 := by
  intro g M hM c i j k l
  have a1 : ∀ j k l, Q c 92 fun v u => aux_sym_6281 i u * (aux_decl_364 M v j u * aux_decl_364 M v k u * aux_decl_364 M v l u) := fun j k l =>
    rep aux_sym_7527 aux_sym_4847 hM (fun a => (aux_decl_324 aux_sym_7527 aux_sym_7230 hM a j k l).congr fun _ _ _ => by ring) i
  have a2 : ∀ k l, Q c 93 fun v u => aux_sym_6281 j u * (aux_sym_6281 i u * aux_decl_364 M v k u * aux_decl_364 M v l u) := fun k l =>
    rep aux_sym_7527 aux_sym_4847 hM (fun a => (a1 a k l).congr fun _ _ _ => by ring) j
  have a3 : ∀ l, Q c 94 fun v u => aux_sym_6281 k u * (aux_sym_6281 i u * aux_sym_6281 j u * aux_decl_364 M v l u) := fun l =>
    rep aux_sym_7527 aux_sym_4847 hM (fun a => (a2 a l).congr fun _ _ _ => by ring) k
  have aux_sym_6438 : Q c 95 fun _ u => aux_sym_6281 l u * (aux_sym_6281 i u * aux_sym_6281 j u * aux_sym_6281 k u) :=
    rep aux_sym_7527 aux_sym_4847 hM (fun a => (a3 a).congr fun _ _ _ => by ring) l
  have aux_sym_6135 : Q c 95 fun _ u => aux_sym_6281 i u * aux_sym_6281 j u * aux_sym_6281 k u * aux_sym_6281 l u := aux_sym_6438.congr fun _ _ _ => by ring
  exact aux_sym_6135.2.mono

end AuxNs893.C.AuxNs5340
