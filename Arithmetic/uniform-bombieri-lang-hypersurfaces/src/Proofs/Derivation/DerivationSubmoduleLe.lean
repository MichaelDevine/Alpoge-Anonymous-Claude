import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly118
import Proofs.Derivation.DerivationCard
set_option autoImplicit false

namespace AuxNs2186.AuxNs5749.C
open AuxNs2186.C

theorem aux_sym_4187 (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ]
    [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : aux_sym_9017.AuxStruct153 z D) (μ : ValuationSubring K → ℕ) (a b : ℕ) :
    aux_sym_6930 D μ a * aux_sym_6930 D μ b ≤ aux_sym_6930 D μ (a + b) :=
  have r := fun m => ((aux_sym_10921 k K f.fg σ z D f).1 μ m).1
  Submodule.mul_le.2 fun _ p _ q => (r _ _).2 (by simpa only [mul_one] using aux_lem_8568 aux_sym_7975 f ((r _ _).1 p) ((r _ _).1 q))

theorem aux_sym_219 (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9394 : aux_sym_9017.cardDef_144) : AuxNs2186.C.auxDef_4962 := by
  rintro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top f' μ l aux_sym_4494 ⟨aux_sym_7933, u, g, tb, n, hg⟩
  have r := (aux_sym_10921 k K f.fg σ z D f).1 μ
  have h := low fun a m => ((r l).1 _).1 (hg a m)
  obtain ⟨c, c0, hc⟩ := aux_decl_120 aux_sym_7975 f aux_sym_7649 aux_sym_9394 tb n h
  obtain ⟨S, hS⟩ := f.fg
  obtain ⟨d, d0, L, hd⟩ := den aux_sym_7975 f aux_sym_5807 tb n h (Subtype.val : S → K)
  exact ⟨fun c c' => ⟨aux_lem_433 (fun a => (r a).2.1 aux_sym_4494) c, aux_sym_2578 (aux_sym_4187 aux_sym_10921 aux_sym_7975 f μ) c c'⟩, aux_sym_10069 (aux_sym_4187 aux_sym_10921 aux_sym_7975 f μ) (((r 0).1 _).2 aux_sym_6713)
    (fun a => (r a).2.1 aux_sym_4494) (aux_sym_79 f.tb f'.tb.1) top aux_sym_7933 tb.1 n c0 d0 hg (((r _).1 _).2 hc) hS fun a m =>
      ((r _).1 _).2 (hd a (m.imp_right fun q => ⟨⟨a, q⟩, rfl⟩))⟩

end AuxNs2186.AuxNs5749.C
