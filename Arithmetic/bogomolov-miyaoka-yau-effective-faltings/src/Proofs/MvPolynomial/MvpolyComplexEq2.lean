import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank22
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs1324
open MvPolynomial AuxNs6291
open scoped Classical

theorem aux_eq_lem_8931 {K : Type} [Field K] (a : K) (n : ℤ) : a ^ n = a ^ n.toNat * (a ^ (-n).toNat)⁻¹ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp
  · simp [zpow_neg]

section
variable (hD : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) (hK : AlgHomComplexStruct)
variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853}

theorem complex_le_lem_34 (h_step_49761 : mvpolyAlgHomAevalDef_30) (hC : AuxNs4528 Γ C) : ∃ g : Γ.P → ℕ, AuxNs5212 g ∧ ∀ π x, aux_sym_2928 ℂ (C π x).K ≤ g π := by
  obtain ⟨n, aux_sym_5630, hn⟩ := hC.1
  refine ⟨fun π => n π ^ 2, aux_sym_5630.pow (AuxNs5212.const 2), fun π x => ?_⟩
  obtain ⟨G, hG, hd, hz⟩ := hn π x
  exact (h_step_49761 ℂ (C π x).K (C π x).z G (n π) (C π x).top hG hd hz).2.1

include hT hK

theorem aux_lem_19200 (hC : AuxNs4528 Γ C) : AuxNs3672 Γ C fun _ _ => 0 :=
  AuxNs3672.congr (hK.const hC hT.zero) fun _ _ => (map_zero _).symm

theorem aux_sym_5332 (hC : AuxNs4528 Γ C) : AuxNs3672 Γ C fun _ _ => 1 :=
  AuxNs3672.congr (hK.const hC hT.one) fun _ _ => (map_one _).symm

theorem aux_lem_21201 (hC : AuxNs4528 Γ C) {n : Γ.P → ℕ} (aux_sym_5630 : AuxNs5212 n) : AuxNs3672 Γ C fun π _ => (n π : (C π _).K) :=
  AuxNs3672.congr (hK.const hC (hT.nat aux_sym_5630)) fun _ _ => (map_natCast _ _).symm

theorem aux_lem_9411 (hC : AuxNs4528 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : AuxNs3672 Γ C φ) (hψ : AuxNs3672 Γ C ψ) :
    AuxNs3672 Γ C fun π x => φ π x - ψ π x :=
  AuxNs3672.congr (hK.add hC hφ (hK.mul hC (hK.const hC (hT.neg hT.one)) hψ)) fun _ _ => by simp [sub_eq_add_neg]

theorem aux_lem_6604 (hC : AuxNs4528 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : AuxNs3672 Γ C φ) (hψ : AuxNs3672 Γ C ψ) :
    AuxNs3672 Γ C fun π x => φ π x / ψ π x :=
  AuxNs3672.congr (hK.mul hC hφ (hK.inv hC hψ)) fun _ _ => div_eq_mul_inv _ _

theorem of_complex_lem_938 (hC : AuxNs4528 Γ C) {a : ∀ π, Γ.X π → ℂ} {φ : ∀ π x, (C π x).K} (ha : AuxNs3931 Γ a) (hφ : AuxNs3672 Γ C φ) :
    AuxNs3672 Γ C fun π x => a π x • φ π x :=
  AuxNs3672.congr (hK.mul hC (hK.const hC ha) hφ) fun _ _ => Algebra.smul_def _ _

omit hT in
theorem exists_of_complex_lem_23 {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : AuxNs4528 Γ C) (aux_sym_7413 : AuxNs5212 e)
    (hb : ∀ π x f, R π x f → ∃ f', aux_sym_7568 ℂ f' ≤ e π ∧ R π x f') (hR : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) f,
      AuxNs3672 Γ' (ρ.aux_decl_235 C) f → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : AuxNs111 Γ fun π x => ∃ f, R π x f :=
  AuxNs111.congr (hK.ex (W := fun _ => Unit) (R := fun π x f => R π x (f ())) e hC aux_sym_7413
    (fun π x f h => let ⟨f', h1, h2⟩ := hb π x _ h; ⟨fun _ => f', fun _ => h1, h2⟩)
    fun Γ' ρ f hf => hR Γ' ρ (fun π x => f π x ()) (AuxNs5427.aux_lem_373 hf (Hom.aux_sym_169 Γ') fun _ => ()))
    fun _ _ => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

omit hT in
include hD in
theorem of_complex_lem_273 {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : AuxNs4528 Γ C) (aux_sym_7413 : AuxNs5212 e)
    (hb : ∀ π x, (∀ f, aux_sym_7568 ℂ f ≤ e π → R π x f) → ∀ f, R π x f) (hR : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) f,
      AuxNs3672 Γ' (ρ.aux_decl_235 C) f → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : AuxNs111 Γ fun π x => ∀ f, R π x f :=
  AuxNs111.congr (hD.not (exists_of_complex_lem_23 hK (R := fun π x f => ¬R π x f) e hC aux_sym_7413
    (fun π x f h => by_contra fun hn => h (hb π x (fun f' hf' => by_contra fun h' => hn ⟨f', hf', h'⟩) f))
    fun Γ' ρ f hf => hD.not (hR Γ' ρ f hf))) fun _ _ => not_exists_not.symm

end
end AuxNs1324
end aux_sym_5167.aux_sym_7037

