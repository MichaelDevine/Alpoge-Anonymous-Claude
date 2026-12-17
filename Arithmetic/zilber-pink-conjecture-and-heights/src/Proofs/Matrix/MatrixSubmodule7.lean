import Proofs.General.AuxLemmas1575
import Proofs.Matrix.MatrixMod32
import Proofs.IntermediateField.IntermediateFieldMatrixDetLe4
import Proofs.NumberField.NumberFieldPadicMvpolyLe2
import Proofs.Padic.PadicPolyMatrixMem2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs301
open aux_sym_6671 AuxNs4961 AuxNs5415 Matrix
open J (aux_le_lem_12)
section
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_6522 : Prop := ∀ D D' R, aux_sym_5021.AuxNs363 R D → aux_sym_5021.AuxNs363 R D' → ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → aux_sym_6835 (F R') (auxDef_11554 D D' n j)
def auxDef_9928 : Prop := ∀ D U R, aux_sym_5021.AuxNs3660 R D U → aux_sym_6835 (F R) (auxDef_11189 S D U)
def auxDef_3139 : Prop := ∀ D D' U U' f R, aux_sym_5021.AuxNs363 R D → aux_sym_5021.AuxNs3660 R D U → aux_sym_5021.AuxNs3660 R D' U' → f ≤ R → aux_sym_6835 (F R) (auxDef_1725 S D D' U U' f)
def auxDef_13841 : Prop := ∀ D D' U U' R, aux_sym_5021.AuxNs363 R D → aux_sym_5021.AuxNs363 R D' → aux_sym_5021.AuxNs3660 R D U → aux_sym_5021.AuxNs3660 R D' U' → aux_sym_6835 (F R) (auxDef_14013 S D D' U U')
end
variable {F : ℕ → ℕ} {S : aux_sym_10109} {D : AuxStruct54} {R : ℕ}
theorem aux_decl_131 {U} (h : aux_sym_5021.AuxNs3660 R D U) : aux_sym_2788 D R := let ⟨_, _, _, a, _⟩ := h; a.1
theorem aux_lem_31788 (aux_sym_1303 : X.auxDef_1254) (h : auxDef_6106 S) (g : AuxStruct114 F) (i : X.auxDef_8946 F S) : auxDef_9928 (aux_sym_8270 F) S := fun D U R s =>
  aux_sym_6835.aux_sym_212 g 1 99 (h D U _ (aux_sym_1303 _ ((aux_decl_131 s).1.trans (aux_le_lem_12 g R))) (i D U R s))
theorem aux_lem_4167 (aux_sym_1303 : X.auxDef_1254) (h : auxDef_5231 S) (g : AuxStruct114 F) (i : X.auxDef_8946 F S) (aux_sym_9322 : aux_sym_10454 F) : auxDef_3139 (aux_sym_8270 F) S := fun D D' U U' f R c s s' l => by
  obtain ⟨d, -, e⟩ := aux_sym_9322 D R _ (aux_sym_822 c) le_rfl
  obtain ⟨c₀, PP, ⟨-, aux_sym_3555⟩, -, aux_sym_2767⟩ := d.red
  exact aux_sym_6835.aux_sym_212 g 1 99 (h D D' U U' f _ (aux_sym_1303 _ d.aux_sym_7269) (i D U R s) ⟨c.aux_sym_6542, d.aux_sym_10448, ⟨_, le_rfl, fun x m =>
    let ⟨γ, a, P, p, r⟩ := aux_sym_3555 x m; ⟨γ, a, fun U N o n => (aux_sym_2902.aux_sym_463.aux_sym_7465 (aux_sym_2767 P p).1 U _ N r o n).2⟩⟩, e⟩ (i D' U' R s') (l.trans (aux_le_lem_12 g R)))
theorem aux_sym_10612 (h : aux_sym_3450 S) (g : AuxStruct114 F) (co : auxDef_6522 F) (en : auxDef_13763 F S) (is : auxDef_13055 F S) (pl : auxDef_3139 F S) : auxDef_13841 (aux_sym_8270 F) S :=
  fun D D' U U' R c c' s s' => by
  obtain ⟨n, l, co⟩ := co D D' R c c'
  obtain ⟨aux_sym_9789, _, en⟩ : aux_sym_6835 (F^[2] R) _ := en D n _ (c.mono (aux_le_lem_12 g R)) l
  obtain ⟨aux_sym_2016, _, is⟩ := aux_sym_6835.up (is D R c) (aux_sym_3809 g R 1 2)
  have : n ≤ F^[2] R := l.trans (aux_sym_3809 g R 1 2)
  have aux_sym_8675 : aux_sym_6058 (F^[2] R) := (aux_sym_822 c).1.trans (aux_sym_3809 g R 0 2)
  have m := aux_sym_3809 g R 0 3
  exact aux_sym_6835.aux_sym_212 g 4 99 (h D U D' U' _ n aux_sym_9789 aux_sym_2016 (aux_sym_8675.trans (aux_sym_3809 g R 2 4)) en is (co _ (F^[3] R) m (st' (j := 9) g 2 3 (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675)))
    (pl D D' U U' _ _ (c.mono m) (s.mono m) (s'.mono m) (st' (j := 9) g 2 3 (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply mu aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675))))
theorem aux_lem_4579 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (h : cardSumDef_15 S) (g : AuxStruct114 F) (em : auxDef_9501 F) (aux_sym_9323 : aux_sym_5021.aux_sym_8373 F) (aux_sym_9322 : aux_sym_10454 F) (hm : AuxNs4685.AuxNs643 F S)
    (aux_sym_5344 : auxDef_13726 F S) (r1 : auxDef_9928 F S) (pa : auxDef_13841 F S) : X.auxDef_9023 (aux_sym_8270 F) S := fun D R s => by
  obtain ⟨ι, _, E, α, β, l, a, b⟩ := em D R s
  have m := aux_sym_3809 g R 1 2
  have m' := aux_sym_3809 g R 1 3
  have aux_sym_8675 : aux_sym_6058 (F^[2] R) := s.1.trans (aux_sym_3809 g R 0 2)
  refine aux_sym_6835.aux_sym_212 g 4 99 (h D (F^[2] R) (F^[4] R) ι E α β (fun j => {W | aux_sym_5021.AuxNs3660 (F^[3] R) (E j) W}) aux_sym_8675 (aux_sym_3809 g R 2 4)
    (s.2.1.1.trans (aux_sym_3809 g R 0 2)) (l.trans m) (fun j => ?_) b)
  obtain ⟨a1, c, a2, a3, U₀, u, aux_sym_6438⟩ := a j
  have d := aux_sym_9322 _ _ _ (aux_sym_822 c) le_rfl
  refine ⟨⟨⟨a1, U₀, u.aux_sym_6542, aux_sym_6438, ?_, fun γ q o p => ?_⟩, ⟨d.1, d.2.1⟩, hm D _ _ _ (aux_lem_30134 s (aux_le_lem_12 g R)) (aux_sym_822 c) a2 a1, aux_sym_5344 _ _ c⟩,
    aux_sym_5021.aux_sym_10453.mono m a3, fun W w => ⟨r1 _ W _ w, fun j' W' w' => pa _ _ W W' _ (c.mono m') ((a j').2.1.mono m') w w'⟩⟩
  · obtain ⟨N, n⟩ := (aux_sym_10256 _ U₀ _ (L.aux_lem_4423 ⟨a1.2 _ (mem_connectedComponentIn D.mem), u.2.1.1,
      L.aux_lem_33201.2 fun φ => L.eq_of_matrix_linear_map_lem_13 φ (α j) D.y₀ ▸ aux_sym_6438 _⟩)).1
    exact ((aux_sym_9323 _ _ U₀ U₀ ⟨(aux_sym_822 c).1, (aux_sym_822 c).2.1⟩).2.2.2 u.1).2.2.2.1 N n
  · have : F^[2] R ≤ F^[2] R := le_rfl
    have y : F^[2] R * F^[2] R ^ 2 ≤ F^[3] R := st' (j := 9) g 2 3 (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675)
    refine ⟨le_trans p (Submodule.span_mono fun _ ⟨x, v, e, z⟩ => ⟨x, fun i => e ▸ AuxNs924.aux_lem_17504 ((z i).trans (Int.ofNat_le.2 y))
      (le_trans (by decide) (aux_sym_8675.trans (aux_sym_3809 g R 2 3)))⟩), (aux_sym_2639.R.aux_sym_10754 (((lv _ 3).1 γ).1 q).1 u.aux_sym_6542 o).1, ?_⟩
    rw [← (Submodule.equivMapOfInjective (aux_sym_5088 γ).mulVecLin (Function.LeftInverse.injective (g := (aux_sym_5088 γ⁻¹).mulVec) (aux_sym_2639.R.aux_lem_692 γ))
      U₀).finrank_eq]
    exact (u.mono m').2.2
theorem aux_sym_8025 (p : AuxNs2424.auxDef_6416) (r : aux_sym_9078.aux_sym_6091.auxDef_3853) (aux_sym_1303 : X.auxDef_1254) (g : AuxStruct114 F) (nm : AuxNs3439 F S) (h : X.auxDef_9023 F S) : X.auxDef_12649 (aux_sym_8270 F) S := fun D R s => by
  have k := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have b := s.1.trans (aux_le_lem_12 g R)
  have aux_sym_8675 := s.1
  have := s.2.1.1
  refine ⟨aux_sym_6835.up (h D R s) (aux_sym_3809 g R 1 99), aux_sym_6835.aux_sym_212 g 1 99 (E.AuxNs712.aux_le_lem_9097 b S D k.ζ), aux_sym_6835.aux_sym_212 g 1 99 (E.AuxNs712.aux_le_lem_7967 b S D k.r),
    aux_sym_6835.aux_sym_212 g 0 99 (aux_sym_3065.aux_le_lem_5807 aux_sym_8675 (aux_sym_1303 R aux_sym_8675).2.1 p (aux_sym_1303 R aux_sym_8675).2.2 r), aux_sym_6835.up (aux_sym_3065.card_le_of_prime_lem_2 aux_sym_3065.aux_lem_11857 (Fin D.n) 3 _ 1) (st' (j := 9) g 0 99 ?_)⟩
  rw [Fintype.card_fin]
  exact show _ ≤ A 9 R from by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675
end aux_sym_4729.AuxNs301
