import Proofs.WittVector.WittMvpolySubmodule113
import Proofs.WittVector.WittMvpolySubmoduleMem28
import Proofs.WittVector.WittMvpolyRingHom45
import Proofs.WittVector.WittMvpolySubmodule107
import Proofs.WittVector.WittMvpolySubmoduleEq54

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_10288 aux_sym_1547 hom mvpolyDef_326 mvpolyAevalDef_29 mvpolyDef_340 mvpolyDef_67 aux_sym_671)

namespace AuxNs3791

def auxDef_5219 {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : aux_sym_384 fun _ : κ' => n) : aux_sym_384 fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem aux_injective_lem_57 {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (auxDef_5219 n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [auxDef_5219, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)

theorem aux_eq_lem_12973 {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : aux_sym_87 fun _ : κ' => n) :
    aux_sym_377 p 1 (Finsupp.mapDomain (auxDef_5219 n e) a) = aux_sym_377 p 1 a := by
  unfold aux_sym_377
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

theorem aux_mem_lem_2432 {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : AuxStruct4 K fun _ : κ' => n}
    (hF : F ∈ submoduleDef_52 p (fun _ : κ' => n) K 1 1 ⊓ submoduleDef_45 p (fun _ : κ' => n) K 1 k) :
    rename (auxDef_5219 n e) F ∈ submoduleDef_52 p (fun _ : κ => n) K 1 1 ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [submoduleDef_52, mem_restrictSupport_iff] at h1
  rw [submoduleDef_45, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [submoduleDef_52, mem_restrictSupport_iff, support_rename_of_injective (aux_injective_lem_57 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ aux_sym_377 p 1 _
    rw [aux_eq_lem_12973]
    exact h1 hb
  · rw [submoduleDef_45, mem_restrictSupport_iff, support_rename_of_injective (aux_injective_lem_57 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show aux_sym_377 p 1 _ ≤ k
    rw [aux_eq_lem_12973]
    exact h2 hb

theorem le_of_prime_lem_5 {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    aux_sym_8787 p K n k (r ∘ e) ≤ aux_sym_8787 p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (auxDef_5219 n e) F, aux_mem_lem_2432 p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl

theorem mvpoly_eq_lem_147 {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (aux_sym_1547 w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, aux_sym_1547, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X,
      Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl

theorem of_mvpoly_prime_lem_9 {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ) (x : auxDef_12142 Empty Unit s) :
    mvpolyAevalDef_29 (s := s) p n k τ (fun i => i.elim) (mvpolyDef_244 u) x =
      wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [mvpolyAevalDef_29, wittMvpolyEvalDef_5, auxDef_2074, mvpolyDef_326, mvpolyDef_244, mvpoly_eq_lem_147]

theorem eq_of_prime_lem_129 {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    mvpolyDef_340 p n (mvpolyDef_244 u) (fun j _ => g j) j () = auxDef_2733 p n u g j () := by
  simp [mvpolyDef_340, auxDef_2733, mvpolyDef_244]

theorem of_prime_lem_74 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    mvpolyDef_67 (ι := ι) (s := s) p n (fun j _ => g j) j () =
        auxDef_2733 p n (auxDef_11943 (ι := ι) s) g j () := by
  simp [mvpolyDef_67, auxDef_2733, auxDef_11943]

end AuxNs3791

open AuxNs3791 in
theorem aux_lem_23793 : AuxNs3791 := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := aux_sym_5167.E.AuxNs5223.aux_lem_8235 aux_sym_5167.E.AuxNs5223.aux_lem_31158 aux_sym_5167.E.AuxNs5223.aux_lem_26110
    aux_sym_5167.E.AuxNs5223.aux_lem_20942 ι Empty Unit n s k hn hnk τ (fun i => i.elim) (mvpolyDef_244 u)
        (fun j _ => g j) p hτ j hj ()
    (by simpa [mvpolyDef_244] using hk) hg A hA
  rw [eq_of_prime_lem_129] at h1 h2
  rw [of_prime_lem_74] at h2
  refine ⟨h1, ?_⟩
  have hr : mvpolyAevalDef_29 (s := s) p n k τ (fun i => i.elim) (mvpolyDef_244 u) =
      wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u) ∘ Sum.map Empty.elim id := funext (of_mvpoly_prime_lem_9 p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ)
      (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := le_of_prime_lem_5 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_5167.E.AuxNs5223.aux_sym_1369 k)
      (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
