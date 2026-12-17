import Proofs.MvPolynomial.MvpolyComplexComputable12
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3031
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable
open scoped Classical

def complexDef_583 (r m n N i j l : ℕ) (x : ℕ → ℂ) (f : ℂ) : Prop :=
  x (2 * i) * aux_decl_83 1 x j = 0 ∨ aux_sym_7037.AuxNs306 N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * aux_decl_83 1 x j ^ n))
    fun u => if u % 2 = 0 then aux_sym_7037.aux_sym_23 r x u / x (2 * i) else aux_decl_83 1 (aux_sym_7037.aux_sym_23 r x) (u / 2) / aux_decl_83 1 x j

theorem aux_iff_lem_30 (r : ℕ) (x : ℕ → ℂ) (m n N : ℕ) :
    aux_sym_7037.AuxNs11 r x m n N ↔ ∃ f, f ≠ 0 ∧ ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, complexDef_583 r m n N i j l x f := Iff.rfl

abbrev auxDef_9908 : Type := (((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem aux_lem_24491 (T : AuxNs210) : AuxNs125 fun (p : auxDef_9908) w =>
    complexDef_583 p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * k)) (w 1) := by
  have pa : Primrec fun p : auxDef_9908 => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : auxDef_9908 => p.1.1.1.1 := Primrec.fst.comp pa
  have pm : Primrec fun p : auxDef_9908 => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have aux_sym_2030 : Primrec fun p : auxDef_9908 => p.1.1.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have aux_sym_1137 : Primrec fun p : auxDef_9908 => p.1.1.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pa))
  have pi : Primrec fun p : auxDef_9908 => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pj : Primrec fun p : auxDef_9908 => p.1.2 := Primrec.snd.comp Primrec.fst
  have pl : Primrec fun p : auxDef_9908 => p.2 := Primrec.snd
  have two : Primrec fun s : ℕ × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have aux_sym_5301 : Primrec fun s : (auxDef_9908 × ℕ) × ℕ => 2 * s.2 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have hxi : aux_sym_170 fun (p : auxDef_9908) w => w (2 * (2 * p.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hxl : aux_sym_170 fun (p : auxDef_9908) w => w (2 * (2 * p.2 + 1)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hf : aux_sym_170 fun (_ : auxDef_9908) w => w 1 := T.term.var (Computable.const 1)
  have hcj : aux_sym_170 fun (p : auxDef_9908) w => aux_decl_83 1 (fun k => w (2 * k)) p.1.2 :=
    T.term.comp (aux_lem_3562 T) (f := fun p : auxDef_9908 => p.1.2) (v := fun s : auxDef_9908 × ℕ => 2 * s.2) pj.to_comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp
  have hy : aux_sym_170 fun (p : auxDef_9908) w => w 1 * w (2 * (2 * p.2 + 1)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1 + 1) /
      (w (2 * (2 * p.1.1.2)) ^ (p.1.1.1.2.1 * p.1.1.1.2.2.1) * aux_decl_83 1 (fun k => w (2 * k)) p.1.2 ^ p.1.1.1.2.2.1) :=
    T.term.div (T.term.mul hf (T.term.pow hxl (Primrec.succ.comp (Primrec.nat_mul.comp pm aux_sym_2030)).to_comp))
      (T.term.mul (T.term.pow hxi (Primrec.nat_mul.comp pm aux_sym_2030).to_comp) (T.term.pow hcj aux_sym_2030.to_comp))
  have h_step_26491 : aux_sym_170 fun (q : auxDef_9908 × ℕ) w => aux_sym_7037.aux_sym_23 q.1.1.1.1.1 (fun k => w (2 * k)) q.2 :=
    T.term.comp (aux_lem_4831 T) (f := fun q : auxDef_9908 × ℕ => (q.1.1.1.1.1, q.2)) (v := fun s : (auxDef_9908 × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp aux_sym_5301.to_comp
  have hcc : aux_sym_170 fun (q : auxDef_9908 × ℕ) w => aux_decl_83 1 (aux_sym_7037.aux_sym_23 q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) :=
    T.term.comp (aux_lem_20949 T) (f := fun q : auxDef_9908 × ℕ => (q.1.1.1.1.1, q.2 / 2))
      (v := fun s : (auxDef_9908 × ℕ) × ℕ => 2 * s.2)
      (Primrec.pair (pr.comp Primrec.fst) (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))).to_comp aux_sym_5301.to_comp
  have h_step_26216 : aux_sym_170 fun (q : auxDef_9908 × ℕ) w => w (2 * (2 * q.1.1.1.2)) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (pi.comp Primrec.fst))).to_comp
  have h_step_1285 : aux_sym_170 fun (q : auxDef_9908 × ℕ) w => aux_decl_83 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.comp (aux_lem_3562 T) (f := fun q : auxDef_9908 × ℕ => q.1.1.2) (v := fun s : (auxDef_9908 × ℕ) × ℕ => 2 * s.2)
      (pj.comp Primrec.fst).to_comp aux_sym_5301.to_comp
  have hz : aux_sym_170 fun (q : auxDef_9908 × ℕ) w => if q.2 % 2 = 0 then aux_sym_7037.aux_sym_23 q.1.1.1.1.1 (fun k => w (2 * k)) q.2 /
      w (2 * (2 * q.1.1.1.2)) else aux_decl_83 1 (aux_sym_7037.aux_sym_23 q.1.1.1.1.1 fun k => w (2 * k)) (q.2 / 2) /
        aux_decl_83 1 (fun k => w (2 * k)) q.1.1.2 :=
    T.term.ite (b := fun q : auxDef_9908 × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      (T.term.div h_step_26491 h_step_26216) (T.term.div hcc h_step_1285)
  have h0 := eq_zero_of_complex_lem_22 T (T.term.mul hxi hcj)
  have hc := of_complex_computable_lem_3 T (N := fun p : auxDef_9908 => p.1.1.1.2.2.2) aux_sym_1137.to_comp hy hz
  exact aux_lem_22116 (T.term.or h0 hc) fun p w => Iff.rfl

theorem aux_lem_25698 (T : AuxNs210) : AuxNs344 fun (a : ℕ × ℕ × ℕ × ℕ) x => aux_sym_7037.AuxNs11 a.1 x a.2.1 a.2.2.1 a.2.2.2 := by
  have h2 := (T.term.below (aux_lem_24491 T) (n := fun q : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).to_comp).1
  have h1 := aux_le_lem_1022 T h2 (n := fun s : (ℕ × ℕ × ℕ × ℕ) × ℕ => 2 * s.1.1)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)).to_comp
  have h0 := (T.term.below h1 (n := fun a : ℕ × ℕ × ℕ × ℕ => a.1) Computable.fst).1
  have hf := aux_lem_8521 T (T.term.var (f := fun _ : ℕ × ℕ × ℕ × ℕ => 1) (Computable.const 1)) (aux_sym_44 T)
  refine of_complex_lem_888 (exists_of_complex_lem_42 T (T.term.and hf h0).1) fun a x => ?_
  simp only [aux_eq_lem_4154, eq_of_complex_lem_674, aux_iff_lem_30]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

end aux_sym_5167.aux_sym_7037.AuxNs3031
