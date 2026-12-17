module
public import Proofs.MvPolynomial.MvpolyPolyRingHom15
public import Proofs.MvPolynomial.MvpolyPolyIdeal22
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom8
public import Proofs.MvPolynomial.MvpolyPolyFinsupp
public import Proofs.MvPolynomial.MvpolyPolyIdeal4
public import Proofs.MvPolynomial.MvpolyPolyLocalizationEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
namespace AuxNs4388
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem option_of_mvpoly_lem_3 {ι k : Type} [Field k] (c : MvPolynomial ι k) :
    (rename (some : ι → Option ι) c).IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using isWeightedHomogeneous_C (fun o : Option ι => o.elim 1 fun _ => 0) a
  | add f g hf hg => simpa using hf.add hg
  | mul_X f i hf =>
    simpa using hf.mul (isWeightedHomogeneous_X k (fun o : Option ι => o.elim 1 fun _ => 0) (some i))

theorem aux_lem_24034 (hA : AuxNs6076) (aux_sym_5952 : mvpolyRingHomAlgHomDef_12) (hR : mvpolyPrimeCoeffDef_8)
    (hB : mvpolyPrimeOptionDef_5) (hH : mvpolyPolyPrimeDef_4) : AuxNs4388 := by
  intro hIJ h_step_9001 ι α β γ K _ _ _ _ s s' ρ b n w θ u v π ha hS p _ hp d m z i hz
  obtain ⟨c, hc0, hc⟩ := hS p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) d z hz
  refine ⟨c, hc0, fun j a => ?_⟩
  set G : MvPolynomial (Option ι) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) :=
    (rename some c * (X (some (v j)) * X (some (θ a))) ^ p * X (some (u i)) ^ b * X none ^ (p + b)) ^ m with hG
  have h_step_4985 : G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) ((p + b) * m) := by
    have hX : ∀ l : ι, (X (some l) : MvPolynomial (Option ι) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 0 := fun l => by
      simpa using isWeightedHomogeneous_X (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (fun o : Option ι => o.elim 1 fun _ => 0) (some l)
    have hT : (X none : MvPolynomial (Option ι) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)).IsWeightedHomogeneous
        (fun o => o.elim 1 fun _ => 0) 1 := by
      simpa using isWeightedHomogeneous_X (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (fun o : Option ι => o.elim 1 fun _ => 0) none
    have h := (((((option_of_mvpoly_lem_3 c).mul (((hX (v j)).mul (hX (θ a))).pow p)).mul
      ((hX (u i)).pow b)).mul (hT.pow (p + b))).pow m)
    convert h using 1
    simp [smul_eq_mul, mul_comm]
  obtain ⟨P, hP⟩ := hB h_step_9001 ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G fun S _ _ O t y f hf => by
    have := hA hIJ aux_sym_5952 hR ι α β γ K s' ρ b n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) ha c hc S O t y f hf i j a
    simpa [G, aeval_rename, Function.comp_def] using pow_mem this m
  obtain ⟨P', h_step_14139, hP'⟩ := hH ι α β γ K s' ρ n w θ u v π p (lt_of_le_of_lt (Nat.le_add_left _ _) hp) G _ P h_step_4985 hP
  refine ⟨P', h_step_14139, fun S _ _ t y D hD hF => ?_⟩
  dsimp only
  rw [hP' S t y D hD hF]
  simp [G, aeval_rename, Function.comp_def]

end AuxNs4388

public theorem aux_lem_11508 : AuxNs4388 :=
  AuxNs4388.aux_lem_24034 AuxNs4388.aux_lem_4049 AuxNs4388.aux_lem_31512
    AuxNs4388.aux_lem_2274 AuxNs4388.aux_lem_25616
    AuxNs4388.aux_lem_32258

end aux_sym_5167.aux_sym_6953.AuxNs6656
