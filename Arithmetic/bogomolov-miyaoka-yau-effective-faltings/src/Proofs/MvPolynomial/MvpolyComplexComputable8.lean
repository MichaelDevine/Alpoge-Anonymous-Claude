import Proofs.MvPolynomial.MvpolyComplexComputable12
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3031
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable
open scoped Classical

theorem list_lem_11 (T : AuxNs210) : AuxNs344 fun (a : List AuxNs44 × ℕ) x => aux_sym_7037.Proj a.1 a.2 x := by
  have aux_sym_6589 : Primrec fun s : (List AuxNs44 × ℕ) × ℕ => if s.2 < 2 * s.1.2 then 2 * s.2 else 2 * s.2 + 1 :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
  have hR : AuxNs344 fun (a : List AuxNs44 × ℕ) w =>
      auxDef_258 a.1 fun i => w (if i < 2 * a.2 then 2 * i else 2 * i + 1) :=
    of_complex_computable_lem_11 T list_lem_12 (f := fun a : List AuxNs44 × ℕ => a.1) Computable.fst aux_sym_6589.to_comp fun _ _ => Iff.rfl
  refine of_complex_lem_888 (exists_of_complex_lem_42 T hR) fun a x => ?_
  have e : ∀ y : ℕ → ℂ, (fun i => aux_sym_4646 x y (if i < 2 * a.2 then 2 * i else 2 * i + 1)) =
      fun i => if i < 2 * a.2 then x i else y i := fun y => by
    funext i
    split_ifs <;> simp
  show (∃ y, _) ↔ _
  exact exists_congr fun y => by rw [e y]

theorem aux_lem_24497 (T : AuxNs210) : AuxNs125 fun (r : ℕ) x => aux_sym_7037.aux_sym_4546 r x := by
  have h1 : AuxNs125 fun (p : ℕ × ℕ) x => x (2 * p.2) ≠ 0 :=
    aux_lem_8521 T (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp) (aux_sym_44 T)
  have h2 : AuxNs125 fun (p : ℕ × ℕ) x => x (2 * p.2 + 1) ≠ 0 :=
    aux_lem_8521 T (T.term.var (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp)
      (aux_sym_44 T)
  exact aux_lem_22116 (T.term.and (T.term.below h1 (n := fun r : ℕ => r) Computable.id).2
    (T.term.below h2 (n := fun r : ℕ => r) Computable.id).2) fun _ _ => Iff.rfl

def complexDef_578 (r n N l i e : ℕ) (x γ : ℕ → ℂ) (τ f : ℂ) : Prop :=
  x (2 * l + 1) = 0 ∨ aux_sym_7037.AuxNs306 N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else aux_sym_7037.aux_sym_23 r x u / x (2 * l + 1)

theorem aux_iff_lem_46 (r : ℕ) (x : ℕ → ℂ) (n N : ℕ) (γ : ℕ → ℂ) (τ : ℂ) :
    aux_sym_7037.auxDef_55 r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ ∀ l < r, ∀ i < r, ∀ e ≤ 1, complexDef_578 r n N l i e x γ τ f := Iff.rfl

abbrev auxDef_11934 : Type := (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem aux_lem_5325 (T : AuxNs210) : AuxNs125 fun (p : auxDef_11934) w =>
    complexDef_578 p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * (2 * k + 1)))
      (fun k => w (2 * (2 * (k + 1)))) (w (2 * 0)) (w 1) := by
  have pa : Primrec fun p : auxDef_11934 => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : auxDef_11934 => p.1.1.1.1 := Primrec.fst.comp pa
  have aux_sym_2030 : Primrec fun p : auxDef_11934 => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have aux_sym_1137 : Primrec fun p : auxDef_11934 => p.1.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp pa)
  have pl : Primrec fun p : auxDef_11934 => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pi : Primrec fun p : auxDef_11934 => p.1.2 := Primrec.snd.comp Primrec.fst
  have aux_sym_9551 : Primrec fun p : auxDef_11934 => p.2 := Primrec.snd
  have aux_sym_7609 : ∀ {γ : Type} [Primcodable γ] {g : γ → ℕ}, Primrec g → Primrec fun c => 2 * (2 * g c + 1) :=
    fun hg => Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hg))
  have hxl : aux_sym_170 fun (p : auxDef_11934) w => w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) :=
    T.term.var (aux_sym_7609 (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hxi : aux_sym_170 fun (p : auxDef_11934) w => w (2 * (2 * (2 * p.1.2) + 1)) :=
    T.term.var (aux_sym_7609 (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hτ : aux_sym_170 fun (_ : auxDef_11934) w => w (2 * 0) := T.term.var (Computable.const (2 * 0))
  have hf : aux_sym_170 fun (_ : auxDef_11934) w => w 1 := T.term.var (Computable.const 1)
  have hy : aux_sym_170 fun (p : auxDef_11934) w => w 1 * w (2 * (2 * (2 * p.1.2) + 1)) ^ p.1.1.1.2.1 * w (2 * 0) ^ p.2 /
      w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) ^ p.1.1.1.2.1 :=
    T.term.div (T.term.mul (T.term.mul hf (T.term.pow hxi aux_sym_2030.to_comp)) (T.term.pow hτ aux_sym_9551.to_comp))
      (T.term.pow hxl aux_sym_2030.to_comp)
  have hγ : aux_sym_170 fun (q : auxDef_11934 × ℕ) w => w (2 * (2 * (q.2 / 2 + 1))) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).to_comp
  have h_step_26491 : aux_sym_170 fun (q : auxDef_11934 × ℕ) w => aux_sym_7037.aux_sym_23 q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 :=
    T.term.comp (aux_lem_4831 T) (f := fun q : auxDef_11934 × ℕ => (q.1.1.1.1.1, q.2))
      (v := fun s : (auxDef_11934 × ℕ) × ℕ => 2 * (2 * s.2 + 1))
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp (aux_sym_7609 Primrec.snd).to_comp
  have h_step_17619 : aux_sym_170 fun (q : auxDef_11934 × ℕ) w => w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.var (aux_sym_7609 (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (pl.comp Primrec.fst)))).to_comp
  have hz : aux_sym_170 fun (q : auxDef_11934 × ℕ) w => if q.2 % 2 = 0 then w (2 * (2 * (q.2 / 2 + 1))) else
      aux_sym_7037.aux_sym_23 q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 / w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.ite (b := fun q : auxDef_11934 × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      hγ (T.term.div h_step_26491 h_step_17619)
  have h0 := eq_zero_of_complex_lem_22 T hxl
  have hc := of_complex_computable_lem_3 T (N := fun p : auxDef_11934 => p.1.1.1.2.2) aux_sym_1137.to_comp hy hz
  exact aux_lem_22116 (T.term.or h0 hc) fun p w => Iff.rfl

theorem aux_lem_15809 (T : AuxNs210) : AuxNs344 fun (b : ℕ × ℕ × ℕ) u =>
    aux_sym_7037.auxDef_55 b.1 (fun i => u (2 * i + 1)) b.2.1 b.2.2 (fun i => u (2 * (i + 1))) (u 0) := by
  have h2 := aux_le_lem_1022 T (aux_lem_5325 T) (n := fun _ => 1) (Computable.const 1)
  have h1 := (T.term.below h2 (n := fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1)
    (Primrec.fst.comp Primrec.fst).to_comp).1
  have h0 := (T.term.below h1 (n := fun b : ℕ × ℕ × ℕ => b.1) Computable.fst).1
  have hf := aux_lem_8521 T (T.term.var (f := fun _ : ℕ × ℕ × ℕ => 1) (Computable.const 1)) (aux_sym_44 T)
  refine of_complex_lem_888 (exists_of_complex_lem_42 T (T.term.and hf h0).1) fun b u => ?_
  simp only [aux_eq_lem_4154, eq_of_complex_lem_674, Nat.mul_zero, eq_of_complex_lem_904, aux_iff_lem_46]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

theorem list_exists_lem (T : AuxNs210) : AuxNs344 fun (a : List AuxNs44 × ℕ × ℕ × ℕ) z => ∃ x, aux_sym_7037.Proj a.1 a.2.1 x ∧
    aux_sym_7037.aux_sym_4546 a.2.1 x ∧ aux_sym_7037.auxDef_55 a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0) := by
  have odd : Computable fun s : (List AuxNs44 × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
  have hP : AuxNs344 fun (a : List AuxNs44 × ℕ × ℕ × ℕ) w => aux_sym_7037.Proj a.1 a.2.1 fun i => w (2 * i + 1) :=
    of_complex_computable_lem_11 T (list_lem_11 T) (f := fun a : List AuxNs44 × ℕ × ℕ × ℕ => (a.1, a.2.1))
      (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)) odd fun _ _ => Iff.rfl
  have hL : AuxNs344 fun (a : List AuxNs44 × ℕ × ℕ × ℕ) w => aux_sym_7037.aux_sym_4546 a.2.1 fun i => w (2 * i + 1) :=
    of_complex_computable_lem_11 T (aux_lem_24497 T).1 (f := fun a : List AuxNs44 × ℕ × ℕ × ℕ => a.2.1)
      (Computable.fst.comp Computable.snd) odd fun _ _ => Iff.rfl
  have hN : AuxNs344 fun (a : List AuxNs44 × ℕ × ℕ × ℕ) w =>
      aux_sym_7037.auxDef_55 a.2.1 (fun i => w (2 * i + 1)) a.2.2.1 a.2.2.2 (fun i => w (2 * (i + 1))) (w 0) :=
    of_complex_computable_lem_11 T (aux_lem_15809 T) (f := fun a : List AuxNs44 × ℕ × ℕ × ℕ => a.2)
      (v := fun s : (List AuxNs44 × ℕ × ℕ × ℕ) × ℕ => s.2) Computable.snd Computable.snd fun _ _ => Iff.rfl
  refine of_complex_lem_888 (exists_of_complex_lem_42 T (T.fld_2339.and hP (T.fld_2339.and hL hN))) fun a z => ?_
  simp only [eq_of_complex_lem_369, eq_of_complex_lem_674, eq_of_complex_lem_904]

end aux_sym_5167.aux_sym_7037.AuxNs3031
