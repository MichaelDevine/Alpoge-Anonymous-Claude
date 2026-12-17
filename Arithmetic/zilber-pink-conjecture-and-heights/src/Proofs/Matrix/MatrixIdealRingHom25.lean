import Proofs.Matrix.MatrixIdealRingHom4
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal2
import Proofs.Matrix.MatrixIdeal
import Proofs.Matrix.MatrixIdealLocalRingLt
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix X
abbrev auxDef_3897 : Prop := AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e => aux_sym_4778 p e.H e.μ ⊤
theorem aux_lem_32683 (ty : idealDef_53) (fb : derivationIdealRingHomDef) (aux_sym_7426 : idealDef_23) : auxDef_3897 := aux_sym_6671.aux_sym_4504.X.AuxNs3010.up ( (aux_exists_lem_541 (aux_lem_25218 ty fb aux_sym_7426)).mono fun _ ⟨_, h⟩ => h)
theorem aux_lem_10866 (W : auxDef_3897) (aux_sym_6886 : powerSeriesIdealRingHomDef) : powerSeriesRingHomDef_2 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( W.mono fun {_ _ p _} e W ok M c a ha O _ j φ t N a' ha' κ hκ B _ i ψ β φ' x x' G G' Γ Z
    P l st bi f1 f2 aux_sym_2616 ⟨φ₁, l₁, b⟩ ⟨φ₀, l₀, b'⟩ u pr z f => by
  intro β₀ ⟨x₂, Y₂, t₂, s⟩
  have o := aux_sym_10933.aux_lem_7800 e ha' l₀
  obtain ⟨x₁, Y₁, m₁, t₁, f₁⟩ := W.ideal_exists_of_ring_hom_lem_2 o (aux_decl_266 W.hp.1 W.hp.2 P) x' z f
  obtain ⟨rfl, rfl⟩ := W.eq_of_ideal_lem_16 o (aux_decl_266 W.hp.1 W.hp.2 t.1) (aux_sym_5810 t.1.1 (of_ring_hom_lem_14 pr.up β₀)) (of_ring_hom_lem_107 m₁ β₀ (aux_sym_5684 _)) (of_ring_hom_lem_90 t₁ β₀ (aux_sym_5684 _))
    (by rw [← Matrix.map_mul]; exact aux_decl_667 f₁ _) (t₂ φ₀).1 (t₂ φ₀) (aux_lem_12445 (aux_lem_24526 t.1 s))
  obtain ⟨G₁, b₁, -⟩ := ((W.ch _ _ _ o).2.1 B ψ x₁ P l).1
  rw [← Matrix.map_mul] at s
  have := ok.aux_sym_4727 M c a ha O j φ t N a' ha' κ hκ φ' (β.comp x) (β.comp x₁) (G.map β) (G₁.map β) ((Y₁ * Γ).map β) f1 f2
    ⟨φ₁, l₁, aux_lem_18129 b β aux_sym_2616⟩ ⟨φ₀, l₀, aux_lem_18129 b₁ β aux_sym_2616⟩ (aux_sym_5060 u β)
    (aux_decl_902 (aux_sym_828 pr.aux_sym_1126 ((((W.ch _ _ _ o).2.1 B ψ x' P l).2 _ b').2.2 _ _ _ b₁ t₁)) β aux_sym_2616) (aux_decl_667 f₁ β) s
  rw [← bi] at this
  exact ⟨x₁, Y₁, aux_lem_3969 t₁, fun k q h => aux_lem_2370 st (aux_sym_6886 p 0 O φ W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2.1.1 k _ (aux_eq_lem_13763 β q ▸ this k q h)⟩)
theorem aux_lem_18442 (W : auxDef_3897) (aux_sym_6011 : idealDef_6) : idealRingHomCoprimeDef_4 := aux_sym_6671.aux_sym_4504.AuxNs4825.up ( (W.aux_decl_400 (aux_exists_lem_268 aux_sym_6011)).mono fun {_ _ p _} e ⟨W, _, aux_sym_6011⟩ r ok M c a ha a' ha' N κ f f' Γ k k' j d
    ⟨x₂, Y₂, t₂, s⟩ up hk ⟨Z, z, aux_sym_403, aux_sym_5944⟩ aux_sym_1282 i u π hi hu hπ => by
  obtain ⟨aux_sym_1403, iA, -, ad⟩ := aux_sym_6011 r
  obtain ⟨u', π', hu', hπ', pd', -⟩ := ad d j aux_sym_1282
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  obtain rfl : π = π' := Subtype.ext (hπ.trans hπ'.symm)
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := hk k (Or.inl rfl)
  obtain ⟨k1', aux_sym_1630⟩ := hk k' (Or.inr rfl)
  obtain ⟨φ₀, l₀⟩ := aux_sym_10933.aux_exists_lem_184 e ha'
  have o := aux_sym_10933.aux_lem_7800 e ha' l₀
  have := pd'.2.2.1
  have E := W.aux_sym_1573 _ _ this pd'.2.2.2.1
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨Z', hZ'⟩ : ∃ Z' : aux_sym_3583 _ (r.A d), ∀ c, (Z' c).1 = r.τ.1 ^ j * Z c := ⟨fun c => ⟨_, aux_sym_1403 (by omega) (aux_sym_5944 c)⟩, fun _ => rfl⟩
  have e1 : (ex e.H (π • Z') * Γ.map i).map (r.A d).subtype = ex e.H ((p : r.O) • Z) * Γ.map r.ι := by
    rw [Matrix.map_mul, E.aux_eq_lem_8174, ← hi, show (r.A d).subtype ∘ (π • Z') = (p : r.O) • Z from funext fun c =>
      show π.1 * (Z' c).1 = p * Z c by rw [hπ, hZ', mul_assoc, ← mul_assoc _ _ (Z c), ← mul_pow, Units.inv_mul, one_pow, one_mul]]
    rfl
  obtain ⟨Z₁, z₁, f₁⟩ := E.left (Γ := (k'⁻¹ * Γ * k).map i) (Z := Z') pd'.2.1 (IsAdicComplete.le_jacobson_bot _ pd'.2.2.2.2.1) (of_ring_hom_lem_48 k1' i)
    (aux_decl_667 aux_sym_1630 i) (fun c h => z c fun q => h (Subtype.ext (by rw [hZ', q, mul_zero]; rfl))) (by
      rw [← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (det_lem_27 k1'), Matrix.map_mul, ← mul_assoc]
      exact aux_sym_3805 (fun s t h => Subtype.ext ((congrFun₂ e1 s t).trans (aux_sym_403 s t h))) (aux_decl_667 aux_sym_5555 i))
  obtain ⟨x', Y, m₁, t₁, f₂⟩ := W.ideal_exists_of_ring_hom_lem_2 o pd' (i.comp f') z₁ f₁
  have U := aux_sym_5810 r.aux_sym_3807.1.1 (of_ring_hom_lem_14 (aux_lem_6271 (aux_lem_28887 k1') up aux_sym_5336) r.ι)
  have aux_sym_4538 : ∀ t ev, r.aux_sym_9184 d t ev → ev.comp (i.comp MvPowerSeries.C) = e.ι := fun t ev h => RingHom.ext fun c =>
    (congrArg ev (Subtype.ext (DFunLike.congr_fun hi (MvPowerSeries.C c)))).trans (h.2.2.1 c (iA d _))
  rw [← hi] at t₂ s U ⊢
  have f₃ := aux_decl_667 f₂ (r.A d).subtype
  rw [Matrix.map_mul] at f₃
  obtain ⟨rfl, rfl⟩ := W.eq_of_ideal_lem_16 o (aux_decl_266 W.hp.1 W.hp.2 r.aux_sym_3807.1) U (of_ring_hom_lem_107 m₁ _ (le π _ hπ)) (of_ring_hom_lem_90 t₁ _ (le u _ hu)) f₃ (t₂ φ₀).1 (t₂ φ₀)
    (aux_lem_12445 (aux_lem_24526 r.aux_sym_3807.1 s))
  have s' : AuxNs5395 e N a a' κ ((r.A d).subtype.comp (i.comp MvPowerSeries.C)) ((r.A d).subtype.comp (i.comp f))
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) := by rw [Matrix.map_mul]; exact s
  exact ⟨x', Y, m₁, aux_lem_3969 t₁, s', fun t ev h => ok.aux_sym_9845 M c a ha a' ha' N κ _ _ _
    (aux_sym_4538 t ev h ▸ aux_lem_15158 ev (aux_sym_1379 _ Subtype.val_injective (aux_lem_24526 r.aux_sym_3807.1 s')))⟩)
end aux_sym_6671.aux_sym_4504.aux_sym_6424
