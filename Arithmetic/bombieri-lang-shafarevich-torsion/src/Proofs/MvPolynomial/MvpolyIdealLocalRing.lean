import Proofs.General.AuxDefs10
import Proofs.MvPolynomial.MvpolyMatrixDetEq25
import Proofs.MvPolynomial.MvpolySubmoduleIdealMem
import Proofs.MvPolynomial.MvpolyMatrixDetEq13

set_option autoImplicit false
open MvPolynomial IsLocalRing

theorem aux_sym_7646.D.aux_lem_21814 : aux_sym_7646.D.AuxStruct216 → aux_sym_7646.D.auxDef_193 → aux_sym_7646.D.auxDef_210 → aux_sym_7646.D.idealRingHomDef_19 → aux_sym_7646.D.auxDef_2988 := by
  intro o aux_sym_1771 pr aux_sym_3081 N n d a b K _ _ O I m s q G hG rk aux_sym_6872
  have aux_sym_6682 := o.sat
  by_cases nN : n + 1 ≤ N
  swap
  · refine ⟨0, 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 h => (nN ?_).elim⟩
    obtain ⟨w, i, -⟩ := s.smooth k φ x x0 h
    simpa using i.fintype_card_le_finrank
  obtain ⟨-, p0, aux_sym_861, E, c⟩ := aux_sym_1771 N n d a b K O I m s
  refine aux_sym_10471.aux_sym_216 p0 (fun f h => (aux_sym_6682 N _ _).1 (Ideal.mem_map_of_mem _ h)) (fun c l => ?_) c aux_sym_6682 o.gen o.cramer o.fld_2043 o.closure m
    (W.AuxNs6006.aux_lem_27953 aux_sym_6682 m) aux_sym_861 G hG nN aux_sym_6872 rk (fun k _ φ => ?_) (fun k _ φ e γ ι κ μ l l' S S' => by rw [aux_sym_7657.aux_lem_289 o.cramer]; rfl)
    fun k _ φ x x0 => ?_
  · rw [aux_sym_2069, Ideal.mem_comap, map_C, (residue_eq_zero_iff c).2 ((O.valuation_lt_one_iff c).2 l), C_0]
    exact zero_mem _
  · have aux_sym_8407 := fun J => ((aux_sym_6682 N O J).2.2.2.2.2.2 k φ).2.1
    obtain ⟨e, -, r, -⟩ := (o.gen N O _ G).2.2.2 k φ
    refine (aux_sym_3081 N n k _ ((I.comap (map O.subtype)).map (map φ)) (aux_sym_10091 φ G) ⟨fun F _ ψ => ?_, fun F _ ψ x x0 h => ?_⟩
      (fun j => Ideal.mem_map_of_mem _ (aux_sym_6872.le ((aux_sym_6682 N O _).1 (Ideal.subset_span ⟨j, rfl⟩)))) ((r _).1 rk) fun F _ ψ x h => ?_).1
    · rw [Ideal.map_map, show (map ψ).comp (map φ) = map (ψ.comp φ) from RingHom.ext (map_map φ ψ)]
      exact s.integral F _
    · have h := (aux_sym_8407 _ F ψ x).1.1 ⟨x0, h⟩
      rw [(aux_sym_8407 _ F ψ x).2 h]
      exact s.smooth F _ x x0 h.2
    · rw [e] at h
      exact (aux_sym_8407 _ F ψ x).1.2 (aux_sym_6872 ▸ ((aux_sym_6682 N O _).2.2.2.1 F _ x).1.2 ((aux_sym_8407 _ F ψ x).1.1 h))
  · obtain ⟨k', _, φ', x', x1, h⟩ := pr N O k φ x x0
    refine ⟨k', _, φ'.comp (residue O), x', x1, fun z => ⟨x1, fun f hf => (eval₂_map _ _ _ _).symm.trans ?_⟩, h⟩
    exact (((aux_sym_6682 N _ _).2.2.2.1 k' φ' x').1.2 ((((aux_sym_6682 N O _).2.2.2.2.2.2 _ (residue O)).2.1 k' φ' x').1.2 z)).2 _ hf
