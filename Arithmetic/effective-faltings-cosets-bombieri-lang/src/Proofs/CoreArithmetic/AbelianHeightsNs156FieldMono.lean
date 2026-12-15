module
public import Proofs.CoreArithmetic.AbelianHeightsNs156CoreArithmeticEqPart6

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open NumberField Arithmetic2.V.EffectiveForm

variable {B B' : ℕ → ℕ} {b b' : ℕ}

theorem CoreArithmeticFieldNs10.mono (h : CoreArithmeticFieldNs10 b) (hb : b ≤ b') : CoreArithmeticFieldNs10 b' :=
  fun M hM => h M (hb.trans hM)

theorem CoreArithmeticFieldNs32.mono (h : CoreArithmeticFieldNs32 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs32 B' :=
  fun r hr f h₁ h₂ h₃ h₄ => h r hr f h₁ h₂ h₃ fun i hi => h₄ i (hi.trans_le (hB r))

theorem CoreArithmeticFieldNs16.mono (h : CoreArithmeticFieldNs16 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs16 B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem CoreArithmeticFieldNs40.mono (h : CoreArithmeticFieldNs40 B) (hB : ∀ g, B g ≤ B' g) : CoreArithmeticFieldNs40 B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem CoreArithmeticFieldNs6.mono (h : CoreArithmeticFieldNs6 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs6 B' :=
  fun r f h₁ h₂ h₃ => h r f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem CoreArithmeticFieldNs2.mono (h : CoreArithmeticFieldNs2 b) (hb : b ≤ b') :
    CoreArithmeticFieldNs2 b' :=
  fun g h₁ h₂ a c hc h₃ => h g h₁ h₂ a c hc fun i hi => h₃ i (hi.trans_le hb)

section Field

variable {F : Type} [Field F] [NumberField F] {g : ℕ}

theorem CoreArithmeticFieldNs46.mono (h : CoreArithmeticFieldNs46 F g b) (hb : b ≤ b') : CoreArithmeticFieldNs46 F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem CoreArithmeticFieldNs22.mono (h : CoreArithmeticFieldNs22 F g b) (hb : b ≤ b') :
    CoreArithmeticFieldNs22 F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem CoreArithmeticFieldNs24.mono (h : CoreArithmeticFieldNs24 F B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs24 F B' := fun g hg => (h g hg).mono (hB g)

theorem CoreArithmeticFieldNs42.mono (h : CoreArithmeticFieldNs42 F B)
    (hB : ∀ g, B g ≤ B' g) : CoreArithmeticFieldNs42 F B' := fun g hg => (h g hg).mono (hB g)

end Field

theorem CoreArithmeticFieldNs.mono (h : CoreArithmeticFieldNs B)
    (hB : ∀ g, B g ≤ B' g) : CoreArithmeticFieldNs B' :=
  fun g F _ _ hF => ⟨(h g F hF).1.mono (hB g), (h g F hF).2.mono (hB g)⟩

theorem CoreArithmeticFieldNs36.mono (h : CoreArithmeticFieldNs36 B)
    (hB : ∀ g, B g ≤ B' g) : CoreArithmeticFieldNs36 B' :=
  fun g f α h₁ h₂ h₃ h₄ n hn => h g f α h₁ h₂ h₃ h₄ n ((hB g).trans hn)

theorem TensorLiouvilleNs52.mono {α : Type} [PseudoMetricSpace α] {n : ℕ} {T : Set α} {p : Fin n → α}
    (h : TensorLiouvilleNs52 b T p) (hb : b ≤ b') : TensorLiouvilleNs52 b' T p :=
  fun z hz i => (h z hz i).mono hb

theorem CoreArithmeticFieldNs8.mono (h : CoreArithmeticFieldNs8 B) (hB : ∀ g, B g ≤ B' g) : CoreArithmeticFieldNs8 B' :=
  fun g S hS a b c hab u w h₁ h₂ h₃ h₄ => (h g S hS a b c hab u w h₁ h₂ h₃ h₄).mono (hB g)

theorem CoreArithmeticFieldNs4.mono (h : CoreArithmeticFieldNs4 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs4 B' :=
  fun g S hS c r hr u w h₁ h₂ h₃ h₄ => (h g S hS c r hr u w h₁ h₂ h₃ h₄).mono (hB g)

theorem CoreArithmeticFieldNs14.mono (h : CoreArithmeticFieldNs14 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs14 B' :=
  fun g S p hp => (h g S p hp).imp (·.mono (hB g))
    fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩

theorem CoreArithmeticFieldNs38.mono (h : CoreArithmeticFieldNs38 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs38 B' := fun g S p hp => (h g S p hp).imp_right (·.mono (hB g))

theorem CoreArithmeticFieldNs34.mono (h : CoreArithmeticFieldNs34 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs34 B' :=
  fun g S p hp => (h g S p hp).imp (fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩)
    (·.mono (hB g))

theorem CoreArithmeticFieldNs18.mono (h : CoreArithmeticFieldNs18 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs18 B' :=
  fun g S p hp => (h g S p hp).imp_right (·.trans (by exact_mod_cast hB g))

theorem CoreArithmeticFieldNs28.mono (h : CoreArithmeticFieldNs28 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs28 B' :=
  fun g S p hp => (h g S p hp).imp fun _ hP => ⟨hP.1, hP.2.1.trans (hB g), hP.2.2⟩

theorem CoreArithmeticFieldNs26.mono (h : CoreArithmeticFieldNs26 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs26 B' := by
  intro g S p hp x ρ hρ
  obtain ⟨y, hy⟩ := h g S p hp x ρ hρ
  refine ⟨y, (Metric.ball_subset_ball ?_).trans hy⟩
  gcongr
  exact hB g

theorem CoreArithmeticFieldNs12.mono (h : CoreArithmeticFieldNs12 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs12 B' :=
  fun g P h₁ h₂ x y h₃ => abelian_heights_prop_lem_178 (h g P h₁ h₂ x y h₃) (hB g)

theorem CoreArithmeticFieldNs30.mono (h : CoreArithmeticFieldNs30 B) (hB : ∀ g, B g ≤ B' g) :
    CoreArithmeticFieldNs30 B' :=
  fun g P h₁ h₂ h₃ x y h₄ => abelian_heights_prop_lem_178 (h g P h₁ h₂ h₃ x y h₄) (hB g)

theorem CoreArithmeticFieldNs44.mono (h : CoreArithmeticFieldNs44 b) (hb : b ≤ b') :
    CoreArithmeticFieldNs44 b' :=
  fun x y h₁ h₂ h₃ h₄ => abelian_heights_prop_lem_178 (h x y h₁ h₂ h₃ h₄) hb

theorem core_arithmetic_eq_of_computable_lem_16 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.2 :=
  (hK.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    (Computable.snd.comp (Computable.snd.comp Computable.snd))))).of_eq fun _ => rfl

theorem core_arithmetic_eq_of_computable_lem_14 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2 + K p.1 p.2.1 p.2.2.2 :=
  Primrec.nat_add.to_comp.comp hA (core_arithmetic_eq_of_computable_lem_16 hK)

theorem core_arithmetic_eq_of_computable_lem_90 {C : ℕ → ℕ → ℕ} (hB : Computable B) (hC : Computable₂ C) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => B p.1 + C p.1 p.2.2.1 :=
  Primrec.nat_add.to_comp.comp (hB.comp Computable.fst)
    (hC.comp Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd)))

end Corollaries.AbelianHeightsNs156
