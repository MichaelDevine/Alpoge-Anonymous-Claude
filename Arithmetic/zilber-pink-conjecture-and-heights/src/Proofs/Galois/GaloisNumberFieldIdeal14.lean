module
public import Proofs.Galois.GaloisNumberFieldIdealDefs2
public import Proofs.Galois.GaloisNumberFieldMatrixEq28

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem aux_lem_9736 (p : aux_sym_360 L) : p.1.aux_decl_50.IsPrime := RingHom.ker_isPrime p.1.ι

def aux_decl_884 {P : Nat.Primes} (hP : aux_sym_8606 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_56202 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    h.AuxNs610 P 𝔓 :=
  (AuxNs610.aux_nonempty_lem h hP 𝔓 h_step_56202).some

def auxDef_2064 (p : aux_sym_360 L) : h.AuxNs610 p.1.P p.1.aux_decl_50 :=
  haveI := aux_lem_9736 p
  h.aux_decl_884 p.2 p.1.aux_decl_50 (ring_hom_mem_lem_6 p.1.ι)

def auxDef_10492 (p : aux_sym_360 L) : AuxNs281 L (𝓞 L) h.W.M p.1.P p.1.aux_decl_50 :=
  h.auxDef_5939 p (h.auxDef_2064 p).aux_sym_10660 (h.auxDef_2064 p).ε (h.auxDef_2064 p).hε (h.auxDef_2064 p).aux_sym_3785 (h.auxDef_2064 p).hε0 (h.auxDef_2064 p).hu
    (h.auxDef_2064 p).hu' (h.auxDef_2064 p).hcard

def auxDef_3202 (p : aux_sym_360 L) : aux_sym_5890 (h.auxDef_10492 p) p.1.ι (h.A.res p.1.P).M :=
  h.aux_decl_974 p (h.auxDef_2064 p).aux_sym_10660 (h.auxDef_2064 p).ε (h.auxDef_2064 p).hε (h.auxDef_2064 p).aux_sym_3785 (h.auxDef_2064 p).hε0 (h.auxDef_2064 p).hu
    (h.auxDef_2064 p).hu' (h.auxDef_2064 p).hcard

end Ext

end aux_sym_9833.Field
