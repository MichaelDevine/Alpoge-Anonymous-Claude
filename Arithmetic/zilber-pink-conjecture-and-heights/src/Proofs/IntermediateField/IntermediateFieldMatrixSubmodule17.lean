import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem8

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs6154
open aux_sym_6671 Matrix aux_sym_4729.AuxNs924 Submodule IntermediateField
open aux_sym_6671.Top (aux_sym_6424 AuxStruct28)
open aux_sym_6671.AuxNs6498.AuxNs6648 (aux_sym_816 T aux_iff_lem_849 aux_eq_lem_14529 aux_eq_lem_2068 aux_eq_lem_6968 aux_le_lem_4503 aux_sym_4144 intermediate_field_lem_47 aux_sym_7269)
variable {F G : Sc} {R : ℕ} {D : AuxStruct54} {E : aux_sym_6424} {p : AuxStruct28 D E}

theorem aux_lem_3270 (g : AuxStruct114 F) (al : p.AuxNs366) (s : aux_sym_2788 D R) : aux_sym_5784 (F (F R)) (aux_sym_816 (T p)) := fun x m => by
  obtain ⟨sl, aux_sym_8367⟩ := aux_iff_lem_965.1 s
  have z := (K.AuxNs366.aux_lem_5573 (Fin D.n) (F R) (Set.range fun q : aux_sym_5908 × Fin D.n => ad D.L ℂ (LT.A.S q.1 (aux_sym_135 D.y₀)) q.2) (aux_sym_8675 g s.1)
    ((Fintype.card_fin _).trans_le (sl.2.1.trans (aux_sym_4613 g R))) (by
      rintro _ ⟨q, rfl⟩ k
      exact aux_sym_8405 g sl (fun i => aux_sym_2284 q.1.toRingHom (aux_sym_2284 Complex.ofRealHom (aux_sym_8367 i))) q.2 k.1)).1
  have U : ∀ y : aux_sym_3583 D.n ℚ, y ∈ aux_sym_816 (T p) ↔ ∀ l ∈ Set.range fun q : aux_sym_5908 × Fin D.n => ad D.L ℂ (LT.A.S q.1 (aux_sym_135 D.y₀)) q.2,
      l ⬝ᵥ (fun i => (y i : ℂ)) = 0 := fun y => (aux_iff_lem_849 al).trans ⟨fun h => Set.forall_mem_range.2 fun q => congrFun (h q.1) q.2,
    fun h σ => funext fun k => h _ ⟨(σ, k), rfl⟩⟩
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {x ∈ aux_sym_816 (T p) | aux_sym_8288 (F (F R)) x}).toAddSubgroup).2
    (fun y a => subset_span (s := {x ∈ aux_sym_816 (T p) | aux_sym_8288 (F (F R)) x}) ⟨(U y).2 a.1, fun i => ?_⟩)
    (z _ ((U _).1 (Submodule.smul_mem _ _ m)) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact aux_lem_17504 (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (aux_sym_5572 g (F R) (k := 1)))) (aux_sym_6691 (aux_sym_8675 g (aux_sym_8675 g s.1)))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem pre (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (g : AuxStruct114 F) (aux_sym_1952 : auxDef_2013 F) (aux_sym_5381 : auxDef_380 F) (s : aux_sym_2788 D R) (al : p.AuxNs366) (n0 : 0 < D.n) :
    AuxNs1705 (F^[5] R) D E AuxStruct28.AuxNs366 := by
  obtain ⟨𝔱, b⟩ := aux_sym_7269 a2 D ⟨E, p, al⟩
  obtain rfl := aux_eq_lem_14529 a2 al b
  have sl := (aux_iff_lem_965.1 s).1
  have t := aux_lem_3270 g al s
  obtain ⟨j⟩ : Nonempty (Fin p.m) := by_contra fun z => by
    have := not_nonempty_iff.1 z
    have e := p.sum.1
    rw [iSup_of_empty] at e
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℚ).1 (e.ge (Submodule.mem_top (x := 1)))) ⟨0, n0⟩)
  have sf : AuxNs367 (F^[4] R) E := aux_le_lem_4503 a2 (adjoin_le_iff.2 fun _ a => a.1) j ⟨0, (p.P j).aux_sym_1814.2⟩ t (fun a m => m.1) fun a m l lE e =>
    subset_adjoin _ _ ⟨lE, (aux_sym_1952 _ _ (aux_sym_3013 g s.1 3) ((Fintype.card_fin _).trans_le (sl.2.1.trans (up g R 0 3)))).2 _ l _
      (aux_sym_8405 g (sl.mono (up g R 0 2)) fun i => aux_sym_2284 (Rat.castHom ℂ) (m.2 i)) ((p.P j).mem _).1 e⟩
  choose P' hP using fun j => aux_sym_5381 D _ D.y₀ E _ _ _ (p.P j) _ E (sl.mono (up g R 0 4)) b.1 (aux_eq_lem_2068 b) (t.mono (up g R 2 4)) sf
    fun a m i => aux_eq_lem_6968 a2 m j i
  refine ⟨aux_lem_32202 (up g R 0 5) s, sf.mono (up g R 4 5), { p with
    P := P'
    aux_sym_7902 := fun j => ⟨aux_sym_4144 (p.aux_sym_7902 j).1 (hP j).2.2, (p.aux_sym_7902 j).2.1, (p.aux_sym_7902 j).2.2.1, (hP j).2.1 ▸ (p.aux_sym_7902 j).2.2.2⟩ },
    fun j => ?_, fun j => (hP j).1⟩
  show ∀ σ μ, aux_sym_6671.Lie.aux_sym_5425 (p.A j) ((P' j).μ σ) μ → ∃ σ', (P' j).μ σ' = μ
  rw [(hP j).2.1]
  exact al j
theorem aux_sym_10991 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (h : aux_sym_10637 F G) (aux_sym_1952 : auxDef_2013 F) (aux_sym_5381 : auxDef_380 F) : auxDef_3777 G := fun D R s sl => by
  have g := h.1
  have aux_sym_5555 : ∀ 𝔱, AuxNs6498.aux_sym_6058 D D.y₀ 𝔱 → AuxNs3992 (G R) D D.y₀ 𝔱 := let ⟨_, _, al⟩ := sl; fun 𝔱 b =>
    ⟨aux_lem_32202 (h.aux_sym_333 R 0) s, b, (aux_eq_lem_14529 a2 al b).symm ▸ (aux_lem_3270 g al s).mono (h.aux_sym_333 R 2), (aux_iff_lem_965.1 s).2.mono (h.aux_sym_333 R 0)⟩
  have aux_sym_9236 := fun E (p : AuxStruct28 D E) al n0 => (pre (p := p) a2 g aux_sym_1952 aux_sym_5381 s al n0).mono (h.aux_sym_333 R 5)
  refine ⟨(aux_sym_7269 a2 D sl).imp aux_sym_5555, aux_sym_5555, D.n.eq_zero_or_pos.elim (fun n0 => ?_) fun n0 => sl.imp fun E ⟨p, al⟩ => aux_sym_9236 E p al n0, aux_sym_9236⟩
  have i : aux_sym_1701 (G R) Complex.I := K.P.aux_lem_32291 (s.1.trans (h.aux_sym_333 R 0)) 1 (by omega) (by simp)
  exact ⟨adjoin ℚ {Complex.I}, aux_lem_32202 (h.aux_sym_333 R 0) s, adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 ⟨mem_adjoin_simple_self ℚ _, i⟩),
    ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      intermediate_field_lem_47 (IsIntegral.of_pow two_pos (Complex.I_sq ▸ isIntegral_one.neg)),
      ⟨top_le_iff.1 fun x _ => (show x = 0 from funext fun i => (i.cast n0).elim0) ▸ Submodule.zero_mem _, fun j => j.elim0⟩,
      fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩

end aux_sym_4729.aux_sym_5021.AuxNs6154
