import Proofs.PowerSeries.PowerSeriesLaurentMatrixEq
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyPowerSeriesMatrix8
import Proofs.MvPolynomial.MvpolyMatrixRingHom44
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs4060)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
open PowerSeries (C X constantCoeff)
variable {p n l N : ℕ} {R S A B O T k : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing O] [CommRing T] [Field k]
  {H : AuxNs4060 n l} {μ : Fin l → ℤ} {φ : A →+* A} {G G' Γ g : aux_sym_5046 n A}
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p}
def laurentRingHomDef_5 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 33)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => auxDef_8836 e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k)
  N x G G' Γ₀, Function.Surjective ρ → ρ p = 0 → aux_sym_7730 e a j x → AuxNs3229 ρ x → AuxNs3051 e a φ x G → IsUnit (aux_decl_814 e.H e.μ G) →
    aux_sym_1456 p e.H e.μ ⊤ G' → IsUnit (aux_decl_814 e.H e.μ G') → AuxNs2478 e N Γ₀ → AuxNs4985 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ aux_sym_8795 D p 3, ∃ x' g G₂, AuxNs3229 ρ x' ∧
      AuxNs120 e.H.L g ∧ AuxNs5395 e N a a' κ j x x' (g * aux_sym_7757 φ G Γ₀ N) ∧ AuxNs3051 e a' φ x' G₂ ∧ AuxNs4985 φ (G'.map (φ ^ N : O →+* O)) G₂ g
theorem aux_lem_20081 (w : auxDef_6781) (aux_sym_4847 : mvpolyDetRingHomDef) (un : auxDef_7272) (la : laurentRingHomAlgHomDef_4) (fb : derivationIdealRingHomDef) (cm : ringHomDef_61) (lw : ringHomDef_125) (lt : ringHomDef_162) (aux_sym_8905 : ringHomDef_143) (aux_sym_3549 : ringHomDef_30) (aux_sym_10534 : subringCoprimeDef) (aux_sym_6886 : ringHomCoprimeDef_2)
    (aux_sym_2646 : ringHomDef_181) (aux_sym_5923 : idealDef_77) (ch : laurentRingHomDef_4) (aux_sym_4243 : ringHomDef_26) (aux_sym_6996 : auxDef_1594) (sp : ringHomSumDef_2) : laurentRingHomDef_5 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  aux_lem_13796 (aux_lem_19660 (aux_lem_30201 fb)) <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 cm)) <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 lw)) <| aux_lem_13796 (aux_lem_19660 lt) <| aux_lem_13796 (aux_lem_19660 (aux_lem_30201 aux_sym_8905)) <| aux_lem_13796 aux_lem_9029 <| aux_lem_13796 aux_sym_3549 <| aux_lem_13796 aux_sym_10534 <|
    aux_lem_13796 aux_sym_6886 <| aux_lem_13796 aux_sym_2646 <| aux_lem_13796 aux_sym_5923 <| aux_lem_13796 ch <| aux_lem_13796 aux_sym_4243 <| aux_lem_13796 aux_sym_6996 <| aux_lem_13796 sp <| of_prime_lem_150 fun D 𝒞 p _ e _ h3 _ sp _ aux_sym_6996 _ aux_sym_4243 _ ch _ aux_sym_5923 _ aux_sym_2646 _ aux_sym_6886 _ aux_sym_10534 _ aux_sym_3549
      _ aux_sym_1573 _ aux_sym_8905 _ lt _ lw _ cm _ fb M aux_sym_3979 a m O _ j φ o k _ _ ρ N x G G' Γ s z P aux_sym_6129 ⟨h_step_30210, la', F⟩ h wn h' aux_sym_9570 c => by
  have o' := ring_hom_lem_21 o
  have up : ∀ (T : Type) [CommRing T] ψ (i : O →+* T) (g : aux_sym_5046 _ T), aux_sym_8272 p φ ψ i → AuxNs120 e.H.L g → aux_sym_10408 p e.H ⊤ N (Γ.map i * g) := fun T _ ψ i g u q => by
    have := aux_sym_94 u.1 u.2.1
    have := aux_lem_25023 w u.1 u.2.1 (i.comp j)
    obtain ⟨r, r1, r2⟩ := aux_sym_9570 (FractionRing T) ((algebraMap T _).comp i)
    exact aux_lem_30840 (aux_sym_1573 T u.1) (IsFractionRing.injective T _) (aux_lem_31527 (aux_decl_274 (aux_sym_10534 _ (fun n c => map_natCast (algebraMap T (FractionRing T)) n ▸
      (of_coprime_lem_15 u.1.2 c).map _) _ r r1)) (of_ring_hom_lem_48 (aux_decl_274 q) _)).1 (by rw [Matrix.map_mul, ← smul_mul_assoc, ← r2]; rfl)
  obtain ⟨J, φ₀, I, T₀, _, h_step_36782, i₀, z₀, l₀, nb, u₀, e1, e2⟩ := aux_sym_2646 M aux_sym_3979 a m O j φ x G (4 * N + 1) o' P ⟨h_step_30210, la', F⟩ h
  replace F := ((aux_sym_3549 _ a m).2 _ la').2 _ l₀ O φ x G o.1 o.2.1 F
  have ok := ((aux_sym_3549 _ a m).2 _ l₀).1
  obtain ⟨⟨aux_sym_2519, -⟩, -, aux_sym_5959, G₀, g1, g2⟩ := I.fr
  obtain ⟨⟨G₁, aux_sym_8244, -⟩, aux_sym_10718⟩ := fb _ _ _ I.ok.1 T₀ h_step_36782 z₀ u₀.1 u₀.2.2.1
  have c1 := cm _ _ _ I.ok.1 T₀ _ _ _ _ _ _ _ ok (fun i => aux_lem_9328 aux_sym_2519.1 (aux_sym_5959 _)) g1 (aux_lem_28022 aux_sym_2519.1 g2) h_step_36782 z₀ _ _ u₀.1 u₀.2.2.1 aux_sym_8244
    (e1 ▸ aux_lem_18129 F u₀.2.2.2.1.symm)
  obtain ⟨⟨Z, u, aux_sym_1323, aux_sym_1492, aux_sym_4257, rfl⟩, -⟩ := lw _ _ _ ok e.W rfl e.ringHomDef_149 J (aux_sym_8840 w _) (w.2 p e.toLoc).2.2.2.1 _ I T₀ h_step_36782 z₀ G₁ u₀.1 u₀.2.2.1 aux_sym_8244
  obtain ⟨n, ln, g₀, a₀, q⟩ := lt T₀ (z₀.comp J.j) h_step_36782 N Z u _ _ u₀.self aux_sym_1323 aux_sym_1492 aux_sym_4257 ((eq_of_ring_hom_lem_158 i₀).symm ▸ h'.map i₀)
    ⟨⟨(aux_sym_10718 _ aux_sym_8244).1, of_ring_hom_lem_201 wn i₀⟩, up T₀ h_step_36782 i₀ _ u₀ (of_ring_hom_lem_48 (aux_lem_28887 (aux_decl_274 aux_sym_2519)) z₀).1, aux_lem_2262 c1 (of_ring_hom_lem_214 c u₀.2.2.2.1.symm)⟩
  rw [aux_eq_lem_10263 c1, ← aux_eq_lem_14773 u₀.2.2.2.1.symm, aux_lem_25977 (aux_sym_1904 aux_sym_2519.1)] at q
  have := u₀.2.1.isPrime
  obtain ⟨a₁, κ, V₁, π₁, y₁, g₁, S₁, Q, r1, r2⟩ := aux_sym_5923 N M aux_sym_3979 a m J φ₀ I l₀ nb n ln ((aux_sym_6695 p T₀).comap z₀) inferInstance
    (aux_sym_6671.aux_sym_6522.aux_le_lem z₀ (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, z₁, u₁, aux_sym_1252, -⟩ := un.1 p _ _ T₀ π₁ aux_decl_168 V₁.pad ((aux_sym_4847 p _ _ J (aux_sym_8840 w _)).1 _ _ S₁.2.2.1) h_step_36782 z₀ Q u₀.self r1 r2
  have u' := u₀.comp u₁
  obtain ⟨ρ', f, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := aux_lem_9205 la u' s (o.2.2.2.eq_of_le (RingHom.ker_ne_top ρ) ((Ideal.span_singleton_le_iff_mem _).2 z)).symm
  have aux_sym_7858 : z₁.comp (π₁.comp I.x) = (i.comp i₀).comp x := by rw [← RingHom.comp_assoc, aux_sym_1252, RingHom.comp_assoc, ← e1]; rfl
  obtain ⟨V, v, b, π, y, g, -, ⟨aux_sym_9404, h_step_36973, hm, aux_sym_4870, S⟩, rfl, h_step_42991⟩ := ch N _ M aux_sym_3979 a m J φ₀ I l₀ nb n a₁ κ V₁ π₁ y₁ g₁ S₁ T k ρ' z₁ u₁.1 t1 t2 fun r => by
    obtain ⟨d, hd⟩ := aux_sym_6129 r
    rw [aux_sym_7858, show ρ' ((i.comp i₀).comp x r) = f _ from (DFunLike.congr_fun aux_sym_9222 (x r)).trans (congrArg f hd.symm)]
    exact (aux_sym_9739 _).2 (RingHom.isIntegralElem_map (f.comp (aux_sym_6390.aux_sym_6886 k)))
  obtain ⟨f1, -, aux_sym_2616, -⟩ := aux_sym_4243 M aux_sym_3979 a m b aux_sym_9404 N κ V _ _ _ S
  have aux_sym_755 : v.comp V.j = (i.comp i₀).comp j := by rw [← hm.aux_sym_4775, ← RingHom.comp_assoc π₁, aux_sym_1252, RingHom.comp_assoc, ← e2]; rfl
  have a2 := aux_lem_31527 (of_ring_hom_lem_48 (aux_decl_274 aux_sym_4870) v) (aux_lem_28887 (of_ring_hom_lem_48 (aux_decl_274 a₀) i))
  have aux_sym_6595 : (g * n.map V.j * I.e.map (π.comp π₁)).map v = g.map v * (g₀.map i)⁻¹ * (aux_sym_7757 φ G Γ N).map (i.comp i₀) := by
    rw [eq_of_ring_hom_lem_199, ← hm.aux_sym_4775, ← RingHom.comp_assoc π₁, aux_sym_1252, show Matrix.map _ (i.comp i₀) = ((aux_sym_7757 φ G Γ N).map i₀).map i from rfl,
      ← nonsing_inv_mul_cancel_right _ (Matrix.map _ i₀) (det_lem_27 (of_ring_hom_lem_48 (aux_decl_274 aux_sym_2519) z₀)), q, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (det_lem_27 (of_ring_hom_lem_48 (aux_decl_274 a₀) i))]
    rfl
  have P₁ := ((aux_sym_6886 _ N a m b aux_sym_9404 κ _ _ _ _ _).2 f1).1 T v
  replace aux_sym_2616 := aux_sym_2616 T ψ v
  rw [aux_sym_6595, show v.comp ((π.comp π₁).comp I.x) = _ from aux_sym_7858] at P₁ aux_sym_2616
  rw [aux_sym_755] at P₁
  generalize g.map v * (g₀.map i)⁻¹ = g' at a2 P₁ aux_sym_2616
  generalize v.comp y = y' at P₁ aux_sym_2616 h_step_42991
  generalize i.comp i₀ = ι at u' aux_sym_9222 P₁ aux_sym_2616
  have aux_sym_9412 := injective_of_ring_hom_lem_12 (o'.aux_decl_279 u') o.1 u'.1.1
  have key : ∀ (T' : Type) [CommRing T'] χ (γ γ' : T →+* T'), aux_sym_8272 p ψ χ γ → γ.comp ι = γ'.comp ι →
      γ.comp y' = γ'.comp y' ∧ g'.map γ = g'.map γ' := fun T' _ χ γ γ' d d' => by
    have d₁ := u'.comp d
    have A := ((aux_sym_6886 _ N a m b aux_sym_9404 κ _ _ _ _ _).2 P₁).1 T' γ'
    have A₀ := ((aux_sym_6886 _ N a m b aux_sym_9404 κ _ _ _ _ _).2 P₁).1 T' γ
    rw [Matrix.map_mul] at A₀
    have aux_sym_10248 := det_lem_27 (of_ring_hom_lem_48 a2 γ)
    rw [← RingHom.comp_assoc j, ← RingHom.comp_assoc x, Matrix.map_mul, show (Matrix.map _ ι).map γ' = (aux_sym_7757 φ G Γ N).map (γ'.comp ι) from rfl,
      ← d', ← nonsing_inv_mul_cancel_right _ (g'.map γ') aux_sym_10248, mul_assoc] at A
    obtain ⟨_, r, r', d2, d3⟩ := (sp M aux_sym_3979 b aux_sym_9404 T' ((γ.comp ι).comp j) d.1 _ (aux_lem_15787 h_step_36973 (aux_lem_17792 h3 h_step_36973))).2
    obtain ⟨aux_sym_5663, aux_sym_6133, -⟩ := d3 _ _ _ (aux_sym_6996 M aux_sym_3979 a m T' _ χ ⟨d.1, d.2.2.1, by
      rw [← RingHom.comp_assoc, d₁.2.2.2.1, RingHom.comp_assoc, o.2.2.1]; rfl, d.2.1⟩ N _ _ b aux_sym_9404 b aux_sym_9404 κ h_step_36973 κ h_step_36973 _ _ _ _
      ⟨_, l₀, aux_lem_18129 F d₁.2.2.2.1.symm⟩ ((h.map (γ.comp ι)).imp fun _ u => u.trans (eq_of_ring_hom_lem_158 _).symm) (aux_lem_31527 (of_ring_hom_lem_48 a2 γ') (aux_lem_28887 (of_ring_hom_lem_48 a2 γ))).1.1
      A₀ A) (aux_sym_2728 la d d' s t1 t2 aux_sym_9222 aux_sym_8421 aux_sym_9739 h_step_42991 d2) (aux_sym_94 d.1 d.2.1).toNontrivial
    exact ⟨aux_sym_5663, by rw [← nonsing_inv_mul_cancel_right _ (g'.map γ') aux_sym_10248, aux_sym_6133, one_mul]⟩
  obtain ⟨x', rfl⟩ := ring_hom_eq_lem_35 aux_sym_9412 y' fun r => un.2 p O T φ ψ ι _ aux_decl_168 o' u' fun T' _ χ γ γ' d _ d' => DFunLike.congr_fun (key T' χ γ γ' d d').1 r
  choose g₂ hg using fun r t => un.2 p O T φ ψ ι (g' r t) aux_decl_168 o' u' fun T' _ χ γ γ' d _ d' => congrFun₂ (key T' χ γ γ' d d').2 r t
  obtain rfl : (of g₂).map ι = g' := Matrix.ext hg
  rw [← Matrix.map_mul] at P₁ aux_sym_2616
  obtain ⟨⟨h_step_51544, lb⟩, aux_sym_1352⟩ := aux_sym_3549 _ b aux_sym_9404
  obtain ⟨⟨G₂, aux_sym_1654, -⟩, -⟩ := fb _ _ _ (aux_sym_1352 _ lb).1 O φ x' o.1 o.2.1
  refine ⟨b, aux_sym_9404, κ, h_step_36973, x', of g₂, G₂, fun r => aux_lem_6345 (fun r => ⟨r, rfl⟩) (RingHom.IsIntegralElem.of_map f.injective
    ((aux_sym_9739 _).1 ((DFunLike.congr_fun aux_sym_9222 (x' r)) ▸ h_step_42991 r))), ⟨of_ring_hom_lem_59 o.1 o.2.2.2 u'.2.1.ne_top ι a2.1.1, fun r => Matrix.map_injective aux_sym_9412 (by
      simp only [Matrix.map_mul, ← aux_eq_lem_10227, ← aux_eq_lem_1058, a2.1.2])⟩, ((aux_sym_6886 _ N a m b aux_sym_9404 κ O j x x' _).1 T ι).2.2 (o'.aux_decl_279 u') u'.1.1 P₁, ⟨_, lb, aux_sym_1654⟩, ?_⟩
  obtain ⟨-, ⟨-, ⟨Γ', d1⟩, -⟩, d2⟩ := (aux_sym_8905 O φ N G G' Γ o.1 ⟨⟨((fb _ _ _ ok O φ x o.1 o.2.1).2 G F).1, wn⟩,
    mul_one Γ ▸ up O φ (.id O) 1 o' (aux_lem_28096 (Λ := ⊤)).1, c⟩).1
  have d3 : AuxNs4985 φ G G₂ (of g₂ * aux_sym_7757 φ G Γ N) := Matrix.map_injective aux_sym_9412 (Matrix.map_mul.trans ((aux_sym_2616 _ _ u'.1 u'.2.2.1
    ⟨_, l₀, aux_lem_18129 F u'.2.2.2.1.symm⟩ ⟨_, lb, aux_lem_18129 aux_sym_1654 u'.2.2.2.1.symm⟩).trans ((congrArg (fun f : O →+* T => Matrix.map _ f * G.map ι)
      u'.2.2.2.1).trans (Matrix.map_mul (f := ι) (L := (of g₂ * aux_sym_7757 φ G Γ N).map φ)).symm)))
  refine aux_eq_lem_12856 (o.1.1.pow (2 * (2 * N))) ?_
  rw [← mul_one (G₂ * _), ← mul_one (Matrix.map _ φ * _), ← mul_smul_comm, ← mul_smul_comm, ← d1, ← mul_assoc, mul_assoc G₂, d3,
    Matrix.map_mul, mul_assoc _ _ G, ← d2]
  simp only [mul_assoc])
theorem aux_lem_30991 : auxDef_11771 := aux_sym_6671.aux_sym_4504.AuxNs5550.up ( of_prime_lem_150 fun _ _ _ _ e _ _ => e.fld_1150.fld_331)
theorem aux_lem_22660 (w : auxDef_6781) (aux_sym_6886 : ringHomCoprimeDef_2) (hc : ringHomDef_148) (ex : laurentRingHomDef_5) (aux_sym_6996 : auxDef_1594) (aux_sym_6762 : powerSeriesRingHomDef_4) : auxDef_12291 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  aux_lem_13796 aux_sym_6886 <| aux_lem_13796 hc <| aux_lem_13796 ex <| aux_lem_13796 aux_sym_6996 <| aux_lem_13796 aux_sym_6762 <| of_prime_lem_150 fun D 𝒞 p _ e _ _ _ aux_sym_6762 _ aux_sym_6996 _ ex _ hc _ aux_sym_6886 => ⟨ex, aux_sym_6996, aux_sym_6762,
    fun M aux_sym_3979 a m O _ j φ o N a' m' κ x x' Γ h => by
      have := aux_sym_94 o.1 o.2.2.2
      have := aux_lem_25023 w o.1 o.2.2.2 j
      obtain ⟨h1, h2, -⟩ := (hc M aux_sym_3979 a m a' m' N κ).2 (FractionRing O) _ _ _ _ (((aux_sym_6886 _ N a m a' m' κ O j x x' Γ).1 _ (algebraMap O _)).1 h)
      have k : ∀ u, IsAlgebraic ((algebraMap O (FractionRing O)).comp x).range (algebraMap O (FractionRing O) u) →
          IsAlgebraic ↥(x.range ⊔ j.range) u := fun u q =>
        (q.of_ringHom_of_comp_eq ((algebraMap O _).restrict x.range _ (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)) (algebraMap O _)
          (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, r, rfl⟩, rfl⟩) (IsFractionRing.injective O _) rfl).ringHom_of_comp_eq
          (Subring.inclusion le_sup_left) (RingHom.id O) (Subring.inclusion_injective _) rfl
      exact ⟨fun i => k _ (h1 i), fun i i' => k _ (h2 i i')⟩,
    fun M aux_sym_3979 a m a' m' N κ ξ aux_sym_444 Γ => ((hc M aux_sym_3979 a m a' m' N κ).1 ξ aux_sym_444 Γ).1⟩)
end aux_sym_6671.aux_sym_6390
