import Proofs.MvPolynomial.MvpolyComplexComputable8
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3031
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable
open scoped Classical

abbrev listDef_15 : Type := (List AuxNs44 × ℕ × ℕ × ℕ) × AuxNs44

theorem complex_list_lem (T : AuxNs210) (C : aux_sym_7037.auxDef_218) :
    AuxNs344 fun (a : List AuxNs44 × ℕ × ℕ × ℕ) (_ : ℕ → ℂ) => aux_sym_7037.complexListDef_7 a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hc : aux_sym_170 fun (q : listDef_15 × ℕ) w => aux_decl_83 (w 1) (fun i => w (2 * i)) q.2 :=
    T.term.cons (φ := fun (_ : listDef_15) w => w 1) (ψ := fun (q : listDef_15 × ℕ) w => w (2 * q.2))
      (T.term.var (Computable.const 1)) (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp)
  have aux_sym_1515 : aux_sym_170 fun (b : listDef_15) w => b.2.val (aux_decl_83 (w 1) fun i => w (2 * i)) :=
    T.term.val (c := fun b : listDef_15 => b.2) Computable.snd hc
  have S1 : AuxNs125 fun (b : listDef_15) w => b.2.val (aux_decl_83 (w 1) fun i => w (2 * i)) ≠ 0 :=
    aux_lem_8521 T aux_sym_1515 (aux_sym_44 T)
  have aux_sym_6589 : Primrec fun s : listDef_15 × ℕ => if s.2 = 0 then 1 else 2 * (s.2 - 1) :=
    Primrec.ite (aux_eq_zero_lem_1017.comp Primrec.snd) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
  have hNF : AuxNs344 fun (b : listDef_15) w => ∃ x, aux_sym_7037.Proj b.1.1 b.1.2.1 x ∧ aux_sym_7037.aux_sym_4546 b.1.2.1 x ∧
      aux_sym_7037.auxDef_55 b.1.2.1 x b.1.2.2.1 b.1.2.2.2 (fun i => aux_decl_83 (w 1) (fun i => w (2 * i)) (i + 1))
        (aux_decl_83 (w 1) (fun i => w (2 * i)) 0) :=
    of_complex_computable_lem_11 T (list_exists_lem T) (f := fun b : listDef_15 => b.1) Computable.fst aux_sym_6589.to_comp fun b w => by simp
  have aux_sym_7370 := C listDef_15 _ hNF
  have aux_sym_10280 : AuxNs344 fun (b : listDef_15) γ => ∃ τ, b.2.val (aux_decl_83 τ γ) ≠ 0 :=
    of_complex_lem_888 (exists_of_complex_lem_42 T S1.1) fun b γ => by
      simp only [aux_eq_lem_4154, eq_of_complex_lem_674]
      exact complex_iff_lem_36
  have E2 : AuxNs344 fun (b : listDef_15) γ => ¬∃ τ, b.2.val (aux_decl_83 τ γ) ≠ 0 ∧ ¬∃ x, aux_sym_7037.Proj b.1.1 b.1.2.1 x ∧
      aux_sym_7037.aux_sym_4546 b.1.2.1 x ∧ aux_sym_7037.auxDef_55 b.1.2.1 x b.1.2.2.1 b.1.2.2.2 γ τ :=
    C listDef_15 _ (of_complex_lem_888 (exists_of_complex_lem_42 T (T.fld_2339.and S1.1 aux_sym_7370)) fun b γ => by
      simp only [aux_eq_lem_4154, eq_of_complex_lem_674]
      exact complex_iff_lem_36)
  have h_step_51213 := T.fld_2339.any (l := fun a : List AuxNs44 × ℕ × ℕ × ℕ => aux_sym_7203 a.2.2.2) (T.fld_2339.and aux_sym_10280 E2)
    (computable_lem_178.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hodd := of_complex_computable_lem_11 T h_step_51213 (f := fun a : List AuxNs44 × ℕ × ℕ × ℕ => a)
    (v := fun s : (List AuxNs44 × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1) Computable.id
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
    (S := fun a w => ∃ p ∈ aux_sym_7203 a.2.2.2, (∃ τ, p.val (aux_decl_83 τ fun i => w (2 * i + 1)) ≠ 0) ∧
      ¬∃ τ, p.val (aux_decl_83 τ fun i => w (2 * i + 1)) ≠ 0 ∧ ¬∃ x, aux_sym_7037.Proj a.1 a.2.1 x ∧ aux_sym_7037.aux_sym_4546 a.2.1 x ∧
        aux_sym_7037.auxDef_55 a.2.1 x a.2.2.1 a.2.2.2 (fun i => w (2 * i + 1)) τ) fun _ _ => Iff.rfl
  refine of_complex_lem_888 (exists_of_complex_lem_42 T hodd) fun a _ => ?_
  simp only [eq_of_complex_lem_369]
  constructor
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, aux_iff_lem_331.2 hp, h1, ?_⟩
    rintro ⟨τ, hτ, hn⟩
    exact hn (h2 τ hτ)
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, aux_iff_lem_331.1 hp, h1, fun τ hτ => ?_⟩
    by_contra hn
    exact h2 ⟨τ, hτ, hn⟩

end aux_sym_5167.aux_sym_7037.AuxNs3031
