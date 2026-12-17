import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
set_option autoImplicit false

namespace AuxNs6005.aux_sym_1872
end AuxNs6005.aux_sym_1872
namespace AuxNs3345.aux_sym_1872
open AuxNs6005 AuxNs6005.aux_sym_1872
variable [AuxNs51]
open MvPolynomial aux_sym_10583 AuxNs Matrix AuxNs5267 AuxNs3482
open Fintype (card)
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248
theorem aux_sym_10642 {n : ℕ} (u : Fin n → aux_sym_7787) : aux_decl_372 (Fin.cons 1 u : Fin (n + 1) → aux_sym_7787) ≤ ∑ i, aux_decl_372 ![1, u i] := by
  induction n with
  | zero => exact ((congrArg aux_decl_372 (_root_.funext (Fin.cases rfl (·.elim0)) : (Fin.cons 1 u : Fin 1 → aux_sym_7787) = _)).trans (aux_sym_10840 1)).le
  | succ n ih =>
    have := AuxNs223.aux_le_lem_6177 (fun p : Fin 2 × Fin (n + 1) => ![1, u 0] p.1 * (Fin.cons 1 (Fin.tail u) : Fin (n + 1) → aux_sym_7787) p.2)
      (Fin.cons (0, 0) (Fin.cons (1, 0) fun i : Fin n => (0, i.succ)) : Fin (n + 2) → _)
    rw [aux_eq_lem_14068 (fun e => one_ne_zero (congrFun e 0)) fun e => one_ne_zero (congrFun e 0)] at this
    rw [Fin.sum_univ_succ]
    exact ((congrArg aux_decl_372 (_root_.funext (Fin.cases (one_mul _).symm (Fin.cases (mul_one _).symm fun _ =>
      (one_mul _).symm)))).trans_le this).trans (add_le_add_right (ih _) _)
theorem aux_sym_6589 {n : ℕ} {u v : Fin n → aux_sym_7787} (p : ∀ i, u i ≠ 0) (q : ∀ i, v i ≠ 0) :
    aux_decl_372 (fun i => (u i)⁻¹ * v i) ≤ ∑ j, ∑ i, aux_decl_372 ![v j * u i, u j * v i] := by
  cases n with
  | zero => exact ((congrArg aux_decl_372 (Subsingleton.elim _ _)).trans (aux_sym_10840 1)).le
  | succ n =>
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => aux_le_lem_7207 _) (Finset.mem_univ 0))
    rw [← aux_eq_lem_2850 _ (div_ne_zero (p 0) (q 0))]
    refine ((AuxNs223.aux_le_lem_6177 (Fin.cons 1 _ : Fin (n + 2) → aux_sym_7787) Fin.succ).trans (aux_sym_10642 _)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← aux_eq_lem_2850 _ (mul_ne_zero (q 0) (p i))]
    have := p i
    have := q 0
    exact congrArg aux_decl_372 (_root_.funext (Fin.forall_fin_two.2 ⟨mul_one _, by simp; field_simp⟩))
variable {M κ δ k g g' e r : ℕ} {D : aux_sym_9860 M κ δ} {H H' : AuxStruct153 M aux_sym_7787} {Y : Set (auxDef_7064 M)}
theorem aux_sym_4293 {m : Fin r → AuxStruct153 M aux_sym_7787} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin r → aux_sym_7787, ∑ l, C (a l) * m l ∈ D.I → a = 0) :
    r ≤ (e + 1) ^ (M + 1) := by
  simpa using (Fintype.linearIndependent_iff.2 fun a z => congrFun (i a (by
    rw [MvPolynomial.ext (∑ l, C (a l) * m l) 0 fun α => ?_]
    · exact zero_mem _
    by_cases d : α.degree = e
    · simpa [coeff_sum] using congrFun z fun i => ⟨α i, Nat.lt_succ_of_le (d ▸ α.le_degree i)⟩
    · exact (IsHomogeneous.sum _ _ _ fun l _ => (h l).C_mul _).coeff_eq_zero d)) : LinearIndependent aux_sym_7787 fun l
      (μ : Fin (M + 1) → Fin (e + 1)) => (m l).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i)).fintype_card_le_finrank
theorem aux_lem_4659 (h : D.aux_sym_10349 g H) (l : g ≤ g') : D.aux_sym_10349 g' H := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem aux_lem_32805 (h : D.aux_sym_10349 g H) (h' : D.aux_sym_10349 g' H') : D.aux_sym_10349 (g + g') (H * H') :=
  let ⟨_, a, b⟩ := h.2; let ⟨_, c, d⟩ := h'.2
  ⟨fun m => (D.prime.mem_or_mem m).elim h.1 h'.1, _, add_le_add a c, b.mul d⟩
theorem card_prod_lem {ι : Type} [Fintype ι] {H : ι → AuxStruct153 M aux_sym_7787} (h : ∀ i, D.aux_sym_10349 g (H i)) : D.aux_sym_10349 (card ι * g) (∏ i, H i) := by
  choose e a b using fun i => (h i).2
  have := D.prime
  exact ⟨fun m => let ⟨i, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; (h i).1 m, _, Finset.sum_le_card_nsmul _ _ _ fun i _ => a i,
    .prod _ _ _ fun i _ => b i⟩
theorem aux_sym_3172 (h : D.aux_sym_10349 g H) : D.aux_sym_10349 (δ * g) (bind₁ D.F H) :=
  let ⟨_, a, b⟩ := h.2
  ⟨fun m => h.1 (aux_sym_340.aux_sym_94 D.prime D.hom D.aux_sym_2222 (by have := D.two; omega) D.maps D.nd m), _, Nat.mul_le_mul_left _ a, b.aeval _ D.aux_sym_2222⟩
theorem aux_sym_7362 (x : auxDef_7064 M) : eval x (bind₁ D.F H) = eval (aux_sym_387 D.F x) H := aeval_bind₁ (R := aux_sym_7787) x D.F H
theorem aux_sym_288 {p : Fin r → AuxStruct153 M aux_sym_7787} (h : ∀ l, (p l).IsHomogeneous e) (i : ∀ a : Fin r → aux_sym_7787, ∑ l, C (a l) * p l ∈ D.I → a = 0)
    (d : D.aux_sym_10647 k Y) (o : D.aux_sym_10349 g H) (l : e + g ≤ k) :
    ∃ y : Fin r → auxDef_7064 M, (∀ i, y i ∈ Y ∧ eval (y i) H ≠ 0) ∧ (of fun i l => eval (y i) (p l)).det ≠ 0 := by
  obtain ⟨f, m, -, n⟩ := Submodule.exists_fun_fin_finrank_span_eq aux_sym_7787 ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0})
  have t : Submodule.span aux_sym_7787 ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0}) = ⊤ := by_contra fun t => by
    obtain ⟨φ, z, u⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 t)
    obtain ⟨x, a, b⟩ := d _ (aux_lem_4659 (aux_lem_32805 (g := e) ⟨fun q => z (LinearMap.pi_ext' fun l => LinearMap.ext_ring (congrFun
      (i (fun l => φ (Pi.single l 1)) q) l)), e, le_rfl, .sum _ _ _ fun l _ => (h l).C_mul _⟩ o) l)
    rw [map_mul, mul_ne_zero_iff] at b
    refine b.1 (Eq.trans ?_ ((congrArg φ (pi_eq_sum_univ' fun l => eval x (p l)).symm).trans (u (Submodule.subset_span ⟨x, ⟨a, b.2⟩, rfl⟩))))
    simp only [map_sum, map_mul, eval_C, map_smul, smul_eq_mul, mul_comm]
  have c := (congrArg (fun V : Submodule aux_sym_7787 _ => Module.finrank aux_sym_7787 V) t).trans ((finrank_top _ _).trans (Module.finrank_fin_fun _))
  choose y a b using fun i => m (Fin.cast c.symm i)
  exact ⟨y, a, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ((_root_.funext b).symm ▸
    n.comp _ (Fin.cast_injective c.symm) : LinearIndependent aux_sym_7787 fun i l => eval (y i) (p l)))).ne_zero⟩
variable (A : AuxStruct17 D.I) {N : ℕ}
abbrev aux_sym_8534 (N : ℕ) := (Σ a, Fin (A.r a)) ⊕ Option (Bool × Fin N)
def ψ (a : Fin 2) (z : auxDef_7064 M) (l : Fin (A.r a)) : aux_sym_7787 := eval z (A.P a l)
variable {A}
def aux_sym_53 (b : aux_sym_8534 A N → auxDef_7064 M) (a : Fin 2) : Matrix (Fin (A.r a)) (Fin (A.r a)) aux_sym_7787 := of fun i => ψ A a (b (.inl ⟨a, i⟩))
def aux_sym_3308 (b : aux_sym_8534 A N → auxDef_7064 M) (a : Fin 2) (t : Option (Bool × Fin N)) : Fin (A.r a) → aux_sym_7787 := (aux_sym_53 b a)ᵀ.adjugate *ᵥ ψ A a (b (.inr t))
theorem aux_eq_lem_14565 (b : aux_sym_8534 A N → auxDef_7064 M) (a i t) : (of fun l => ψ A a (b (if l = i then .inr t else .inl ⟨a, l⟩))).det = aux_sym_3308 b a t i := by
  rw [aux_sym_3308, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
  exact congrArg det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [aux_sym_53, updateRow_apply, e])
structure aux_sym_10849 (m : Fin N → AuxStruct153 M aux_sym_7787) (b : aux_sym_8534 A N → auxDef_7064 M) : Prop where
  fr : ∀ a, (aux_sym_53 b a)ᵀ.adjugate.det ≠ 0
  aux_sym_3308 : ∀ a t i, aux_sym_3308 b a t i ≠ 0
  im : ∀ s, b (.inr (some (true, s))) = aux_sym_387 D.F (b (.inr (some (false, s)))) ∧ D.I ≤ aux_sym_407 aux_sym_7787 (b (.inr (some (false, s))))
  aux_sym_9054 : (of fun s l => eval (b (.inr (some (false, s)))) (m l)).det ≠ 0
theorem aux_sym_7739 {G G' j : ℕ} {m : Fin N → AuxStruct153 M aux_sym_7787} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin N → aux_sym_7787, ∑ l, C (a l) * m l ∈ D.I → a = 0)
    (ok : D.AuxNs149 k G) (le : A.e + A.r 0 + A.r 1 ≤ j) (o : D.aux_sym_10349 g H) (l : e + (g + j * (j + 2) + δ * (g + j * (j + 2))) ≤ G)
    (l' : δ * G' ≤ G) :
    ∃ b : aux_sym_8534 A N → auxDef_7064 M, aux_sym_10849 m b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : aux_sym_7787, c • b t ∈ D.P G' := by
  have aux_sym_5420 := D.aux_sym_19 ((Nat.le_mul_of_pos_left G' (two_pos.trans_le D.two)).trans l')
  have iA : ∀ a (c : Fin (A.r a) → aux_sym_7787), ∑ l, C (c l) * A.P a l ∈ D.I → c = 0 := fun a c q => _root_.funext
    (Fintype.linearIndependent_iff.1 (A.ind a) c (Eq.trans (by
      simp only [C_mul', ← Ideal.Quotient.mkₐ_eq_mk aux_sym_7787, map_sum, map_smul]) (Ideal.Quotient.eq_zero_iff_mem.2 q)))
  have := A.ne
  have := Nat.le_mul_of_pos_left (j + 2) (show 0 < j by omega)
  choose y aux_sym_2778 y2 using fun a => aux_sym_288 (A.hom a) (iA a) ok.dense o (by omega)
  have f : ∀ a, (of fun i => ψ A a (y a i))ᵀ.adjugate.det ≠ 0 := fun a => by
    rw [det_adjugate, det_transpose]; exact pow_ne_zero _ (y2 a)
  have aux_sym_9003 := aux_lem_4659 (aux_lem_32805 o (card_prod_lem (g := j + 2) (H := fun t : Σ a, Fin (A.r a) =>
    ∑ l, C ((of fun i => ψ A t.1 (y t.1 i))ᵀ.adjugate t.2 l) * A.P t.1 l) fun t => ⟨fun q => f t.1 (det_eq_zero_of_row_eq_zero t.2
      (congrFun (iA _ _ q))), _, by omega, .sum _ _ _ fun l _ => (A.hom t.1 l).C_mul _⟩)) (g' := g + j * (j + 2))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simp; omega)) _)
  obtain ⟨x, x1, aux_sym_9368⟩ := ok.dense _ (aux_lem_4659 aux_sym_9003 (by omega))
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_288 h i ok.dense (aux_lem_32805 aux_sym_9003 (aux_sym_3172 aux_sym_9003)) l
  let w : Option (Bool × Fin N) → auxDef_7064 M := fun t => t.elim x fun t => cond t.1 (aux_sym_387 D.F (z t.2)) (z t.2)
  have aux_sym_3055 : ∀ t, eval (w t) _ ≠ 0 ∧ ∃ c : aux_sym_7787, c • w t ∈ D.P G' := Option.forall.2 ⟨⟨aux_sym_9368, 1, (one_smul aux_sym_7787 x).symm ▸ aux_sym_5420 x1⟩, Prod.forall.2
    (Bool.forall_bool.2 ⟨fun s => ⟨left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (aux_sym_7014 s).2), 1, (one_smul aux_sym_7787 (z s)).symm ▸ aux_sym_5420 (aux_sym_7014 s).1⟩,
      fun s => ⟨(aux_sym_7362 _).symm.trans_ne (right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (aux_sym_7014 s).2)), ok.next (D.aux_sym_19 l' (aux_sym_7014 s).1)⟩⟩)⟩
  simp only [map_mul, map_prod, map_sum, eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at aux_sym_3055
  exact ⟨Sum.elim (fun t => y t.1 t.2) w, ⟨f, fun a t i => (aux_sym_3055 t).1.2 ⟨a, i⟩ (Finset.mem_univ _), fun s => ⟨rfl, (aux_sym_7014 s).1.2.1⟩, aux_sym_619⟩,
    Sum.forall.2 ⟨fun t => ⟨(aux_sym_2778 _ _).2, 1, (one_smul aux_sym_7787 (y t.1 t.2)).symm ▸ aux_sym_5420 (aux_sym_2778 _ _).1⟩, fun t => ⟨(aux_sym_3055 t).1.1, (aux_sym_3055 t).2⟩⟩⟩
theorem aux_decl_49 {j n G' : ℕ} {Θ : ℝ} (K : aux_sym_3755 D j n G' Θ) {B : Type} [Fintype B] [Nonempty B] {Q : (B → auxDef_7064 M) → Prop}
    (h : ∀ H, D.aux_sym_10349 (card B ^ n * G') H → ∃ b, Q b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : aux_sym_7787, c • b t ∈ D.P G') (l : ℕ) (u : l ≤ n) :
    ∃ b : Fin l → B → auxDef_7064 M, (∀ i, Q (b i)) ∧ ∀ s : Fin l → B, K.AuxStruct77 l fun i => b i (s i) := by
  classical
  induction l with
  | zero => exact ⟨Fin.elim0, (·.elim0), fun s => (congrArg (K.AuxStruct77 0) (Subsingleton.elim _ _)).mp K.nil⟩
  | succ l ih =>
    obtain ⟨b, q, p⟩ := ih (Nat.le_of_succ_le u)
    choose H o v using fun s => K.snoc l u _ (p s)
    obtain ⟨b', q', p'⟩ := h _ (aux_lem_4659 (card_prod_lem o) (Nat.mul_le_mul_right _ (by
      simpa using Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_succ_le u))))
    refine ⟨Fin.snoc b b', Fin.lastCases (by simpa using q') (by simpa using q), fun s => ?_⟩
    obtain ⟨z, c, m⟩ := p' (s (.last l))
    have c0 : c ≠ 0 := fun t => m.1 (by rw [t, zero_smul])
    obtain ⟨e, -, d⟩ := (o (Fin.init s)).2
    rw [map_prod] at z
    convert K.smul _ _ (Fin.snoc 1 c⁻¹) (Fin.lastCases (by simpa using c0) (by simp)) (v _ _ m ((aux_sym_2857.aux_sym_4595 d c _).trans_ne
      (mul_ne_zero (pow_ne_zero _ c0) (Finset.prod_ne_zero_iff.1 z _ (Finset.mem_univ _))))) using 2 with i
    induction i using Fin.lastCases <;> simp [c0, Fin.init]
theorem aux_decl_264 (det : auxDef_3486) {j n G' : ℕ} {Θ : ℝ} (K : aux_sym_3755 D j n G' Θ) (t0 : 0 ≤ Θ) {m : Fin N → AuxStruct153 M aux_sym_7787} {b : Fin n → aux_sym_8534 K.A N → auxDef_7064 M}
    (q : ∀ l, aux_sym_10849 m (b l)) (p : ∀ s : Fin n → _, K.AuxStruct77 n fun l => b l (s l)) (a t i i') :
    ∑ l, aux_decl_372 ![aux_sym_3308 (b l) a t i * aux_sym_3308 (b l) a none i', aux_sym_3308 (b l) a none i * aux_sym_3308 (b l) a t i'] ≤ 2 * j * (Θ + n * j) := by
  let ν : Fin 2 × Fin (K.A.r a) → aux_sym_8534 K.A N := fun u => if u = (0, i) then .inr t else if u = (1, i') then .inr none else .inl ⟨a, u.2⟩
  have e : ∀ k, ν (0, k) = (if k = i then .inr t else .inl ⟨a, k⟩) ∧ ν (1, k) = (if k = i' then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (0, k)) = (if k = i then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (1, k)) = if k = i' then .inr t else .inl ⟨a, k⟩ := fun k =>
    ⟨by simp [ν], by simp [ν], by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i' <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have := det _ n (K.C a) (fun l u => ψ K.A a (b l (ν u))) (fun _ => Equiv.swap (0, i) (1, i')) Θ (K.det a) (fun l => by
    simp only [Fin.forall_fin_two, e, aux_eq_lem_14565]
    exact ⟨⟨(q l).aux_sym_3308 _ _ _, (q l).aux_sym_3308 _ _ _⟩, (q l).aux_sym_3308 _ _ _, (q l).aux_sym_3308 _ _ _⟩) t0 fun u => K.ht _ (p fun l => ν (u l)) a
  simp only [Fin.prod_univ_two, e, aux_eq_lem_14565] at this
  have r : (K.A.r a : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by have := K.le; omega) a)
  exact this.trans (by gcongr)
theorem aux_decl_24 (det : auxDef_3486) : aux_sym_10572 := fun M κ δ D k G ok j n G' Θ aux_sym_8598 n0 hG t0 K => by
  classical
  obtain ⟨N, m, m1, aux_sym_1112, aux_sym_9946⟩ := aux_sym_2857.aux_decl_210 D.I (T 10 j)
  have := ok.le
  have le := K.le
  have hN : N ≤ T 13 j := (aux_sym_4293 m1 aux_sym_1112).trans (aux_decl_769 3 10 (((Le.aux_decl_256 le_rfl).add Le.aux_sym_373).pow ((Le.aux_decl_256 (aux_sym_8093 10)).add Le.aux_sym_373)))
  obtain ⟨b, q, p⟩ := aux_decl_49 K (B := aux_sym_8534 K.A N) (fun H o => aux_sym_7739 m1 aux_sym_1112 ok le o (le_trans (by
    have c : Le 7 (T 13 (j + n + G')) (card (aux_sym_8534 K.A N) ^ n * G' + j * (j + 2)) := ((((Le.aux_decl_256 (aux_sym_8093 13 (a := j))).add ((Le.mul Le.aux_sym_373
      (Le.aux_decl_256 (aux_decl_548 hN))).add Le.aux_sym_373)).aux_sym_224 (b := j + (2 * N + 1)) (by simp; omega)).pow (.aux_decl_256 (aux_sym_8093 13))).mul (.aux_decl_256 (aux_sym_8093 13))
        |>.add ((Le.aux_decl_256 (aux_sym_8093 13)).mul ((Le.aux_decl_256 (aux_sym_8093 13)).add Le.aux_sym_373))
    exact aux_decl_769 10 13 ((Le.aux_decl_256 (aux_decl_548 le_rfl)).add ((c.mono (k := 8)).add ((Le.aux_decl_256 (aux_sym_8093 13)).mul c)))) hG)
      (le_trans (aux_decl_769 1 0 ((Le.aux_decl_256 (aux_sym_8093 0)).mul (Le.aux_decl_256 (aux_sym_8093 0)))) hG)) n le_rfl
  let S := fun l (u : Fin 2 × Bool × Fin N) => ∑ i, ∑ i', aux_decl_372 ![aux_sym_3308 (b l) u.1 (some u.2) i * aux_sym_3308 (b l) u.1 none i',
    aux_sym_3308 (b l) u.1 none i * aux_sym_3308 (b l) u.1 (some u.2) i']
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨l, -, s⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun l => ∑ u, S l u)
      (g := fun _ => (T 20 j : ℕ) * (Θ / n + 1)) (by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (j * (j * (2 * j * (Θ + n * j)))) fun u _ => ?_).trans ?_
    · have r : (K.A.r u.1 : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by omega) _)
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_comm.trans_le (Finset.sum_le_card_nsmul _ _ _ fun i' _ =>
        aux_decl_264 det K t0 q p _ _ i i')).trans ?_
      simp only [Finset.card_fin, nsmul_eq_mul]
      gcongr
    · have a : Le 0 (T 13 j) j := .aux_decl_256 (aux_sym_8093 13)
      have c : ((4 * N * (j * (j * (2 * j * (j + 1)))) : ℕ) : ℝ) ≤ (T 20 j : ℕ) := Nat.cast_le.2 (aux_decl_769 5 13 ((Le.mul Le.aux_sym_373 (.aux_decl_256 hN)).mul
        ((a.mono (k := 3)).mul ((a.mono (k := 2)).mul ((Le.mul Le.aux_sym_373 a).mul (a.add Le.aux_sym_373))))))
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm (n : ℝ), mul_add (n : ℝ), mul_div_cancel₀ _ n1.ne']
      refine le_trans ?_ (mul_le_mul_of_nonneg_right c (by positivity))
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      have : 0 ≤ (N : ℝ) * j * j * j * (j * Θ + n) := by positivity
      nlinarith)
  refine ⟨K.A, fun a => diagonal (fun i => (aux_sym_3308 (b l) a none i)⁻¹) * (aux_sym_53 (b l) a)ᵀ.adjugate, Finset.univ.image fun s =>
    b l (.inr (some (false, s))), le, Finset.card_image_le.trans ((Finset.card_fin N).trans_le (aux_decl_548 hN)), fun a => ?_, fun H o => ?_,
      Finset.forall_mem_image.2 fun t _ => ⟨((q l).im t).2, fun a z h => ?_⟩⟩
  · rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((q l).aux_sym_3308 _ _ _)) ((q l).fr a)
  · by_contra! c
    obtain ⟨x, x1, -⟩ := ok.dense H (aux_lem_4659 o ((aux_decl_548 le_rfl).trans hG))
    obtain ⟨i, aux_sym_9368⟩ := Function.ne_iff.1 x1.1
    obtain ⟨e, e1, e2⟩ := o.2
    obtain ⟨a, w⟩ := aux_sym_9946 _ (Nat.sub_add_cancel e1 ▸ (isHomogeneous_X_pow i (T 10 j - e)).mul e2)
    obtain rfl := eq_zero_of_mulVec_eq_zero (q l).aux_sym_9054 (v := a) (_root_.funext fun t => by
      simpa [c _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)), aux_sym_407, mulVec, dotProduct, mul_comm, aeval_eq_eval] using ((q l).im t).2 w)
    refine (D.prime.mem_or_mem (by simpa using w)).elim (fun h => aux_sym_9368 ?_) o.1
    simpa [aux_sym_407] using x1.2.1 (D.prime.mem_of_pow_mem _ h)
  · obtain ⟨β, rfl⟩ : ∃ β, z = b l (.inr (some (β, t))) := h.elim (⟨false, ·⟩) fun h => ⟨true, h.trans ((q l).im t).1.symm⟩
    rw [← mulVec_mulVec]
    exact ((congrArg aux_decl_372 (_root_.funext (mulVec_diagonal _ _))).trans_le (aux_sym_6589 ((q l).aux_sym_3308 a none) ((q l).aux_sym_3308 a (some (β, t))))).trans
      ((Finset.single_le_sum (f := S l) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_7207 _)
        (Finset.mem_univ (a, β, t))).trans s)
end
end AuxNs3345.aux_sym_1872
